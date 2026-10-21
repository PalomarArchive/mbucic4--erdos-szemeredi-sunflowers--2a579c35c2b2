#!/usr/bin/env python3
"""Generate the six-page verification report from retained evidence; no proof rebuild.

From the repository root:
    python3 -m pip install -r docs/report-requirements.txt
    python3 docs/make-verification-report.py --output docs/erdos_szemeredi_lean_verification.pdf

Inputs are the retained verification records, dependency manifest and proof
sources. Mathematical text is an account of that exact reviewed snapshot.
The script rejects changed proof-source hashes, missing final declarations,
nonzero checker exits, or unexpected axiom dependencies before authoring.
"""
from __future__ import annotations
import argparse
from functools import partial
from hashlib import sha256
from io import BytesIO
import json
from pathlib import Path
from xml.sax.saxutils import escape

import matplotlib
matplotlib.use('Agg')
from matplotlib import font_manager, mathtext
from reportlab.lib import colors
from reportlab.lib.pagesizes import A4
from reportlab.lib.styles import ParagraphStyle
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen.canvas import Canvas
from reportlab.platypus import (BaseDocTemplate, Frame, PageTemplate, Paragraph,
                               Spacer, PageBreak, Table, TableStyle)
from svglib.svglib import svg2rlg

PROJECT = Path(__file__).resolve().parents[1]
DATE = '20 October 2026'
NAVY = colors.HexColor('#17314B')
INK = colors.HexColor('#263445')
TEAL = colors.HexColor('#087F83')
MUTED = colors.HexColor('#56677A')
PALE = colors.HexColor('#F0F5F8')
GREEN = colors.HexColor('#196447')
GREEN_BG = colors.HexColor('#EAF4EF')
AMBER = colors.HexColor('#855917')
AMBER_BG = colors.HexColor('#FFF4DE')
RULE = colors.HexColor('#D5DEE5')
PAGE_W, PAGE_H = A4
MARGIN = 43
WIDTH = PAGE_W - 2*MARGIN


def read_json(name):
    return json.loads((PROJECT/name).read_text(encoding='utf-8'))


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def load_evidence():
    direct = read_json('verification/direct-kernels.json')
    export = read_json('verification/export-summary.json')
    surface = read_json('verification/statement-surface-comparison.json')
    preflight = read_json('verification/local-preflight.json')
    source = read_json('verification/source-preflight.json')
    policy = read_json('scripts/policy-provenance.json')
    manifest = read_json('lake-manifest.json')
    build = read_json('verification/build.json')
    assert direct['all_checkers_exit_zero'] and direct['sources_unchanged']
    assert all(v['exit_code'] == 0 for v in direct['checks'].values())
    assert all(export['requested_theorems_present'].values())
    assert set(export['axioms']) == {'propext','Classical.choice','Quot.sound'}
    assert export['unsafe_top_level_declarations'] == []
    assert surface['all_match']
    for name, expected in direct['source_sha256_after'].items():
        assert digest(PROJECT/name) == expected, f'Proof source changed since replay: {name}'
    assert source['source_status'] == 'pass'
    assert build['exit_code'] == 0 and build['kind'] == 'final incremental project build'
    mathlib = next(p for p in manifest['packages'] if p['name']=='mathlib')
    return direct, export, surface, preflight, source, policy, mathlib


def register_fonts():
    fonts = [('Body','DejaVu Sans','normal','normal'),
             ('BodyBold','DejaVu Sans','normal','bold'),
             ('BodyItalic','DejaVu Sans','italic','normal'),
             ('Mono','DejaVu Sans Mono','normal','normal')]
    for name, family, style, weight in fonts:
        path = font_manager.findfont(font_manager.FontProperties(family=family,style=style,weight=weight))
        pdfmetrics.registerFont(TTFont(name,path))
    pdfmetrics.registerFontFamily('Body',normal='Body',bold='BodyBold',italic='BodyItalic',boldItalic='BodyBold')
    matplotlib.rcParams.update({'svg.fonttype':'path','mathtext.fontset':'stix'})


STYLES = {}

def initialize_styles():
    STYLES.update({
      'body': ParagraphStyle('body',fontName='Body',fontSize=9.7,leading=13.8,textColor=INK,spaceAfter=7),
      'small': ParagraphStyle('small',fontName='Body',fontSize=8.5,leading=12,textColor=MUTED,spaceAfter=6),
      'tiny': ParagraphStyle('tiny',fontName='Body',fontSize=7.6,leading=10.6,textColor=MUTED,spaceAfter=5),
      'h1': ParagraphStyle('h1',fontName='BodyBold',fontSize=23,leading=28,textColor=NAVY,spaceAfter=12),
      'h2': ParagraphStyle('h2',fontName='BodyBold',fontSize=12.3,leading=16,textColor=NAVY,spaceBefore=10,spaceAfter=7),
      'h3': ParagraphStyle('h3',fontName='BodyBold',fontSize=10.2,leading=14,textColor=TEAL,spaceBefore=7,spaceAfter=5),
      'label': ParagraphStyle('label',fontName='BodyBold',fontSize=8.8,leading=12,textColor=TEAL,spaceAfter=7),
      'table': ParagraphStyle('table',fontName='Body',fontSize=8.6,leading=12,textColor=INK,spaceAfter=0),
      'tablehead': ParagraphStyle('tablehead',fontName='BodyBold',fontSize=8.4,leading=11.5,textColor=NAVY,spaceAfter=0),
      'mono': ParagraphStyle('mono',fontName='Mono',fontSize=8.2,leading=12,textColor=INK,spaceAfter=0),
      'hash': ParagraphStyle('hash',fontName='Mono',fontSize=7.1,leading=10.2,textColor=INK,spaceAfter=0),
      'url': ParagraphStyle('url',fontName='Body',fontSize=7.8,leading=10.5,textColor=TEAL,spaceAfter=6,splitLongWords=1),
    })


def p(text,style='body'):
    return Paragraph(text,STYLES[style])


def code(text):
    rows = [[p(escape(line) if line else ' ', 'mono')] for line in text.strip('\n').splitlines()]
    out = Table(rows,colWidths=[WIDTH],hAlign='LEFT')
    out.setStyle(TableStyle([('BACKGROUND',(0,0),(-1,-1),PALE),('BOX',(0,0),(-1,-1),.5,RULE),
                            ('LEFTPADDING',(0,0),(-1,-1),10),('RIGHTPADDING',(0,0),(-1,-1),10),
                            ('TOPPADDING',(0,0),(-1,-1),2),('BOTTOMPADDING',(0,0),(-1,-1),2),
                            ('TOPPADDING',(0,0),(-1,0),8),('BOTTOMPADDING',(0,-1),(-1,-1),8)]))
    return out


def equation(text,size=18,max_width=WIDTH-20):
    data=BytesIO()
    mathtext.math_to_image('$'+text+'$',data,format='svg',dpi=300,
                         prop=font_manager.FontProperties(size=size),color='#17314B')
    data.seek(0)
    drawing=svg2rlg(data)
    scale=min(1.0,max_width/drawing.width)
    drawing.scale(scale,scale)
    drawing.width*=scale
    drawing.height*=scale
    drawing.hAlign='CENTER'
    return drawing


def table(headers,rows,widths,padding=7):
    contents=[[p(h,'tablehead') for h in headers]]
    contents += [[cell if not isinstance(cell,str) else p(cell,'table') for cell in row] for row in rows]
    out=Table(contents,colWidths=widths,hAlign='LEFT',repeatRows=1)
    out.setStyle(TableStyle([('BACKGROUND',(0,0),(-1,0),PALE),
      ('VALIGN',(0,0),(-1,-1),'TOP'),('LINEBELOW',(0,0),(-1,0),.7,RULE),
      ('LINEBELOW',(0,1),(-1,-1),.35,RULE),('LEFTPADDING',(0,0),(-1,-1),8),
      ('RIGHTPADDING',(0,0),(-1,-1),8),('TOPPADDING',(0,0),(-1,-1),padding),
      ('BOTTOMPADDING',(0,0),(-1,-1),padding)]))
    return out


def callout(title,text,kind='green'):
    bg,fg=(GREEN_BG,GREEN) if kind=='green' else (AMBER_BG,AMBER)
    out=Table([[p(f'<font color="{fg.hexval()}"><b>{title}</b></font>','body')],
               [p(text,'body')]],colWidths=[WIDTH],hAlign='LEFT')
    out.setStyle(TableStyle([('BACKGROUND',(0,0),(-1,-1),bg),('BOX',(0,0),(-1,-1),.5,bg),
                            ('LEFTPADDING',(0,0),(-1,-1),12),('RIGHTPADDING',(0,0),(-1,-1),12),
                            ('TOPPADDING',(0,0),(-1,0),9),('BOTTOMPADDING',(0,-1),(-1,-1),8),
                            ('TOPPADDING',(0,1),(-1,1),0),('BOTTOMPADDING',(0,0),(-1,0),0)]))
    return out


def footer(canvas,doc):
    canvas.saveState()
    canvas.setFillColor(TEAL)
    canvas.rect(MARGIN,PAGE_H-29,31,3,fill=1,stroke=0)
    canvas.setFillColor(MUTED)
    canvas.setFont('Body',7.4)
    canvas.drawString(MARGIN+41,PAGE_H-29,'ERDŐS-SZEMERÉDI  |  LEAN VERIFICATION')
    canvas.drawRightString(PAGE_W-MARGIN,PAGE_H-29,DATE)
    canvas.setStrokeColor(RULE)
    canvas.setLineWidth(.6)
    canvas.line(MARGIN,38,PAGE_W-MARGIN,38)
    canvas.setFont('Body',7.4)
    canvas.drawString(MARGIN,24,'Main theorem proofs complete; Palomar verification and human metadata remain pending.')
    canvas.drawRightString(PAGE_W-MARGIN,24,f'{doc.page} / 6')
    canvas.restoreState()


def page_start(number,title,subtitle=None):
    s=[] if number==1 else [PageBreak()]
    s += [p(f'VERIFICATION REPORT  /  {number:02d}','label'),p(title,'h1')]
    if subtitle: s.append(p(subtitle,'small'))
    return s


def create_report(output):
    direct,ex,surface,preflight,source,policy,mathlib=load_evidence()
    register_fonts(); initialize_styles()
    story=[]
    # 1. Outcome and exact targets.
    story += page_start(1,'The Erdős-Szemerédi<br/>sunflower conjecture',
      'Lean formalization and submission-readiness report for the manuscript of Matija Bucić, Fankang He, and Hyunwoo Lee. Received and reviewed on 20 October 2026; no publication date is asserted. [M]')
    story += [callout('The three main claims are fully proved in Lean.',
      'The complete Solution development compiled and its fresh dependency export was accepted by <b>leanchecker, strict NanoDa, and con-ron in verified mode</b>. The proof dependencies contain only the three standard axioms listed on page 3. [V1-V3]'),Spacer(1,9)]
    story += [p('Exact results covered','h2'),p('<b>Theorem 1: set families.</b> For integers k ≥ 3 and N ≥ 1, every family of subsets of an N-element set with no sunflower of k distinct members satisfies:'),
      equation(r'|\mathcal{F}|\ \leq\ 3\left(2-\frac{1}{16k^3}\right)^N',20),Spacer(1,8),
      p('<b>Theorem 2: vector families.</b> For k ≥ 3, D ≥ 1, and n ≥ 0, every vector-sunflower-free family V in a D-letter alphabet to the n-th power satisfies:'),
      equation(r'|V|\ \leq\ \left((2k)^{\frac{2}{k-1}}D^{\,1-\frac{1}{k-1}}\right)^n',20),Spacer(1,8),
      p('<b>The usual conjecture.</b> The constant depends on k alone. For every sunflower-free family on N ≥ k - 1 points:'),
      equation(r'\forall k\geq3\;\exists c_k\in(0,2)\;\forall N\geq k-1:\quad |\mathcal{F}|\leq c_k^N.',17),Spacer(1,12)]
    story += [callout('Submission is not yet ready for intake.',
      'The full sandboxed Palomar Comparator could not run because the host refused bubblewrap’s proc mount. Human formalization authorship, maintainership, and a project license are deliberately unset. No Palomar submission or registration occurred. [V4, V6]','amber'),Spacer(1,9),
      p('Scope: Theorems 1 and 2, their proof ingredients, and the no-prefactor conjecture consequence. Introductory literature claims, Section 5 applications, the unpublished induced Erdős-Sauer reduction, and novelty are outside this verification.','small')]
    # 2. Mathematical fidelity and architecture.
    story += page_start(2,'Proof correspondence','The formal development follows the mathematical structure of Sections 3 and 4, while making each finite-domain and boundary argument explicit. [M, V5]')
    story += [p('The same sunflower definitions','h2'),p('A set sunflower is an injective k-tuple of members whose intersections for every pair of distinct indices equal one common core. A vector sunflower is an injective k-tuple for which every coordinate is either constant or pairwise distinct. <b>Fin N</b> and <b>Fin D</b> supply ground sets and alphabets of the required cardinalities; relabeling them does not change these conditions.'),
      table(['Manuscript step','Formal modules','What is proved'],[
       ['Lemma 3','CommonSpace','Contraction against a common annihilator forces injectivity of the evaluation map and hence the cardinality bound.'],
       ['Lemma 4; Observation 5','Basic; Tensor','The product tester is diagonal on every sunflower-free family.'],
       ['Lemma 6','Interpolation','Successive interpolation has the required low-degree expansion and a remainder nonzero exactly on distinct prefixes.'],
       ['Lemma 7','GridExpansion; Tensor','Finite-grid interpolation, a coordinate pigeonhole argument, and the common exponent space yield a finite dimension bound.'],
       ['Theorem 2','Counting; Estimates; VectorBound','A weighted enumerator bounds the number of admissible exponents; the real-power estimate follows.'],
       ['Proposition 8','Reduction; ReductionEstimates','Finite permutation averaging bounds each uniform layer; floor estimates and the binomial theorem sum the layers.'],
       ['Theorem 1; conjecture','Numerical; Conjecture; Main','The alphabet choice gives the explicit saving; finite exceptional dimensions are handled to remove the prefactor.'],
      ],[88,137,WIDTH-225]),Spacer(1,7),
      p('Clarifications made in formalization','h2'),
      p('<b>Zero blocks.</b> When the block count is zero, the encoded family has at most one member. This supplies the boundary case without applying a theorem originally stated only for positive vector dimension.'),
      p('<b>Equivalent finite arguments.</b> Finite weighted counting replaces the probabilistic Chernoff presentation, and permutation double counting implements random-block averaging. The interpolation omits a redundant repeated-prefix branch because the previous remainder already vanishes there.'),
      p('<b>Targets are preserved.</b> The vector result additionally covers n = 0. The identity between (4k²)<super>1/(k-1)</super> and (2k)<super>2/(k-1)</super> is itself proved. No uniformity, density, structural, or unproved intermediate hypothesis is added to the final claims. [V5]')]
    # 3. Checker evidence and trusted assumptions.
    story += page_start(3,'What the checks establish','A fresh export named all three final Solution declarations and contained their proof dependencies. Source hashes were unchanged during replay. [V1, V2]')
    story += [table(['Check','Recorded outcome','Interpretation'],[
      ['Final lake build','Passed; exit 0','Incremental project build using the restored dependency cache.'],
      ['Lean / leanchecker','Accepted; exit 0','The exported solution was accepted by Lean’s default kernel.'],
      ['Strict NanoDa','25,897 declarations;<br/>0 typechecker errors; exit 0','Unpermitted axioms were hard errors; permitting all axioms was explicitly disabled.'],
      ['con-ron --verified','24,461 declarations accepted;<br/>exit 0','A separate replay ran in the checker’s verified mode.'],
      ['Source comparison','3 theorem headers and<br/>6 definition bodies match','Whitespace-normalized source equality, supplemented by an independent semantic review.'],
      ['Palomar Comparator','Vector-only attempt blocked','The host refused the proc mount before comparison; this check has not passed.'],
      ],[115,170,WIDTH-285],padding=5),Spacer(1,10),
      p('NanoDa reported one <i>pretty-printer</i> error, “Unable to print axioms,” with <b>zero typechecker errors</b> and exit code 0. An output-only retry reproduced the warning. Each checker reports its own declaration count. The final project build was incremental, not a clean rebuild. [V1-V3]'),
      p('The dependency closure uses only standard axioms','h2'),
      table(['Lean axiom','Role'],[
       ['propext','Proposition extensionality: logically equivalent propositions may be identified.'],
       ['Classical.choice','Classical choice for witnesses and nonconstructive selections.'],
       ['Quot.sound','Soundness of the quotient construction.'],
      ],[130,WIDTH-130],padding=5),Spacer(1,8),
      p('The export contains these three axioms, no unsafe top-level declarations, and all three requested theorems. The Solution proof dependencies contain no <b>sorryAx</b>, <b>Lean.ofReduceBool</b>, or custom axiom. The three intentional <b>sorry</b> holes occur only in Challenge, which is not imported by Solution. [V1-V3]'),
      p('The outstanding comparison is a separate claim','h2'),
      p('Direct replay checked all three Solution results. Palomar’s sandboxed Comparator also checks that Solution proves the independently stated Challenge. The retained vector-only attempt stopped before comparison; source equality and semantic review do not supply that protocol’s verdict. The failure is:','body'),
      code("bwrap: Can't mount proc on /newroot/proc: Operation not permitted"),Spacer(1,5),
      p('No sandbox was disabled to obtain a Comparator pass. Registry review, registration, endorsement, and human peer review are not claimed. [V4, P1-P2]','small')]
    # 4. Reproducibility.
    story += page_start(4,'Reproduce the verification','Run from the extracted project root. These commands are local verification operations; they do not submit anything to Palomar. The report generator itself never rebuilds the proof.')
    story += [p('1. Use the pinned compiler and dependency snapshot','h2'),
      p('Install the release named in <b>lean-toolchain</b> and retain <b>lake-manifest.json</b>. The project uses Lean <b>4.35.0-rc2</b> and Mathlib revision shown on page 6. Avoid updating dependencies during a reproduction of this snapshot.'),
      code('lake exe cache get\nlake build\nlake env lean scripts/AxiomAudit.lean'),Spacer(1,8),
      p('The build includes the deliberate Challenge holes. Their warnings are expected; the AxiomAudit output for the three Solution results must list only the standard axioms. [V3]'),
      p('2. Regenerate the export and replay the kernels','h2'),
      code('python3 scripts/replay-kernels.py'),Spacer(1,7),
      p('The helper exports the three named Solution declarations, records the compiler and checker binary hashes, and runs leanchecker, strict NanoDa, and con-ron in verified mode. Results are written by default under <b>.lake/direct-kernel-audit</b>. The original exported stream was 124,914,548 bytes; its digest is retained even when the stream is regenerated rather than redistributed. [V1-V2]'),
      p('3. Check source and metadata readiness separately','h2'),
      code('python3 -m pip install -r scripts/preflight-requirements.txt\npython3 scripts/preflight.py --source-only\npython3 scripts/preflight.py'),Spacer(1,7),
      p('The source-only check passed. The ordinary metadata check is <b>expected to fail</b> while the human author, maintainer, and license decisions remain unset. Static preflight does not execute Lean, perform Palomar’s full import and provenance validation, or authenticate anyone’s identity. [V6]'),
      p('4. Complete the isolated comparison on a capable host','h2'),
      code('bash scripts/verify-comparator.sh'),Spacer(1,7),
      p('The host must support bubblewrap and the required namespaces and proc mount. The helper preserves the sandbox and supplies the toolchain’s independent checkers in a generated local configuration. The submitted comparator.json does not allow the submitter to select arbitrary external checker commands. The pinned official reusable workflow is also included for a future exact public repository commit. [P2]'),
      p('To regenerate this document: <font face="Mono" size="8.2">python3 docs/make-verification-report.py</font>. Install reportlab, matplotlib, svglib, and pypdf if needed. The generator reads the retained records and refuses a changed proof-source snapshot.','small')]
    # 5. Remaining preparation and honest scope.
    story += page_start(5,'Palomar readiness','The mathematical formalization is complete. The remaining work concerns the publication snapshot, responsible people, licensing, and the registry’s full verification path. [V6, P1-P3]')
    story += [table(['Item','Current state','Required completion'],[
      ['Lean development','Complete','Preserve the checked sources, exact toolchain, and dependency manifest.'],
      ['Statement surface','Prepared','Challenge and Solution contain the same three result declarations. Re-run full Comparator on the final snapshot.'],
      ['Human responsibility','Unassigned','The responsible people must choose formalization authors and maintainers. Paper authorship does not establish repository responsibility.'],
      ['Project license','Not selected','Choose an applicable SPDX license and an operative root license file. LICENSE.proposed is an unapplied Apache-2.0 proposal.'],
      ['Metadata','Deliberately incomplete','Fill the human and license fields and remove draft markers; run the full local metadata check again.'],
      ['Public repository','Not established','Create or select the intended public repository and fix the exact 40-character commit for review.'],
      ['Full mechanical check','Outstanding','Run the pinned official mechanical preflight and sandboxed Comparator on that exact snapshot.'],
      ['Intake and registration','Not performed','Use the official intake process only after explicit publication/submission instructions.'],
      ],[109,112,WIDTH-221]),Spacer(1,10),
      p('Why the metadata currently fails','h2'),
      p('The local readiness record reports <b>source pass / metadata fail</b>. Empty author and maintainer arrays, an empty project license, the explicit draft header, and the absence of a conventional operative license are intentional. The package does not infer a human formalization author from the manuscript or apply a license without a choice. [V6]'),
      p('What the mathematical review does not certify','h2'),
      p('The checked declarations establish the two quantitative bounds and the usual conjecture with ordinary sunflower definitions. They do not certify every sentence in the source PDF. In particular, this package does not verify the Section 5 applications, the unpublished induced Erdős-Sauer reduction, historical priority, or a novelty claim. It does not imply endorsement by the three manuscript authors.'),
      p('Before actual submission','h2'),
      p('Re-read the current official submission guide and agent protocol; the policy snapshot used here is dated 20 October 2026. The source remains in the submitter’s public repository, and the registry process concerns an exact commit. Successful local tests are evidence for preparation, not a Palomar registration. [P1-P4]')]
    # 6. Durable identifiers and precise sources.
    story += page_start(6,'Provenance and evidence index','Full SHA-256 identifiers below refer to the retained source and checker snapshot. They are evidence identifiers, not claims of publication or a registry record.')
    source_sha='c127b9a031b600d7fef000fc09ed21ea724ff82aa70d7d3c70f72a7d9c141ea7'
    hashes=[('Source manuscript [M]',source_sha),('Solution.lean',direct['source_sha256_after']['Solution.lean']),
            ('Challenge.lean',direct['source_sha256_after']['Challenge.lean']),('Fresh Solution export [V1]',direct['export']['sha256'])]
    for binary in ['leanchecker','nanoda_bin','con-ron']:
        hashes.append((binary+' binary',direct['binaries'][binary]['sha256']))
    story += [table(['Object','SHA-256'],[[label,p(value[:32]+'<br/>'+value[32:],'hash')] for label,value in hashes],[151,WIDTH-151]),Spacer(1,9),
      p('<b>Lean compiler commit:</b> <font face="Mono" size="7.8">'+ex['metadata']['lean']['githash']+'</font><br/><b>Mathlib commit:</b> <font face="Mono" size="7.8">'+mathlib['rev']+'</font>','small'),
      p('Source and retained records','h2'),
      p('<b>[M]</b> Matija Bucić, Fankang He, Hyunwoo Lee, <i>Proof of the Erdős-Szemerédi sunflower conjecture</i>, supplied 16-page PDF; Theorems 1 and 2 and Sections 3-4. Identified by the digest above. Received/reviewed 2026-10-20; publication date and source license unknown.','tiny'),
      p('<b>[V1]</b> verification/direct-kernels.json: exact commands, exit codes, binary/log/source hashes, export digest, and source-stability check.<br/><b>[V2]</b> verification/export-summary.json; leanchecker.log; nanoda.log; con-ron.log; nanoda-config.json.<br/><b>[V3]</b> verification/axioms.log; build.json; build.log; scripts/AxiomAudit.lean.<br/><b>[V4]</b> verification/comparator-vector.log: original sandbox failure.<br/><b>[V5]</b> verification/statement-surface-comparison.json and formal-statement-review.txt.<br/><b>[V6]</b> verification/source-preflight.json; local-preflight.json; formalization.yaml.','tiny'),
      p('Official submission sources','h2')]
    revision=policy['palomar_submission']['revision']
    refs=[
      ('[P1] Palomar submission guide','https://palomar-registry.org/how-to-submit'),
      ('[P2] Pinned official verification workflow',f'https://github.com/PalomarRegistry/PalomarSubmission/blob/{revision}/.github/workflows/submission.yml'),
      ('[P3] Pinned minimum-toolchain policy',f'https://github.com/PalomarRegistry/PalomarSubmission/blob/{revision}/toolchains.json'),
      ('[P4] Agent intake protocol','https://submit.palomar-registry.org/llms.txt')]
    for label,url in refs:
        story.append(p('<b>'+label+'</b>','tiny'))
        story.append(p('<link href="'+escape(url)+'" color="#087F83">'+escape(url)+'</link>','url'))
    story.append(p('Policy and metadata-schema provenance, including exact downloaded-content hashes, is retained in scripts/policy-provenance.json. Reproduction scripts preserve the original logs rather than replacing them with a claim of successful registry verification.','tiny'))
    output.parent.mkdir(parents=True,exist_ok=True)
    doc=BaseDocTemplate(str(output),pagesize=A4,leftMargin=MARGIN,rightMargin=MARGIN,
       topMargin=55,bottomMargin=49,title='Erdős-Szemerédi sunflower conjecture: Lean verification report',
       author='Automated verification report',subject='Formal proof verification and Palomar preparation')
    frame=Frame(MARGIN,49,WIDTH,PAGE_H-104,leftPadding=0,bottomPadding=0,rightPadding=0,topPadding=0)
    doc.addPageTemplates(PageTemplate(id='report',frames=frame,onPage=footer))
    doc.build(story,canvasmaker=partial(Canvas,invariant=1))
    from pypdf import PdfReader
    reader=PdfReader(output)
    assert len(reader.pages)==6, f'Expected six pages, generated {len(reader.pages)}'
    for i,page in enumerate(reader.pages,1):
        text=page.extract_text() or ''
        assert len(text)>200, f'Unexpected blank page {i}'
    print(f'Created {output} ({len(reader.pages)} pages, {output.stat().st_size:,} bytes)')


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output',type=Path,default=PROJECT/'docs'/'erdos_szemeredi_lean_verification.pdf')
    args=parser.parse_args()
    create_report(args.output.resolve())


if __name__=='__main__':
    main()
