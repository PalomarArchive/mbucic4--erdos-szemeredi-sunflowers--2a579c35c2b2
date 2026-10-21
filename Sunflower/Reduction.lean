module

public import Sunflower.Basic
public import Sunflower.ReductionEstimates

/-!
# From vector sunflowers to sunflowers of sets

Finite averaging and block transversals for Proposition 8 of the manuscript.
-/

open scoped BigOperators Pointwise

namespace Sunflower

public section

/-- Double counting for a finite transitive action. If every translate of a
test family meets `A` in at most `M` points, the density of `A` is at most
`M / B.card`. Written without division, this includes empty sets. -/
theorem transitive_action_double_count
    {Γ X : Type*} [Group Γ] [Fintype Γ] [Fintype X] [DecidableEq X]
    [MulAction Γ X] [MulAction.IsPretransitive Γ X]
    (A B : Finset X) (M : ℝ)
    (hbound : ∀ g : Γ, ((B.filter (fun x => g • x ∈ A)).card : ℝ) ≤ M) :
    (A.card : ℝ) * (B.card : ℝ) ≤ (Fintype.card X : ℝ) * M := by
  classical
  have hM : 0 ≤ M := (Nat.cast_nonneg _).trans (hbound 1)
  rcases B.eq_empty_or_nonempty with rfl | ⟨b₀, hb₀⟩
  · simp only [Finset.card_empty, Nat.cast_zero, mul_zero]
    positivity
  let w (x : X) : ℝ := ∑ g : Γ, if g • x ∈ A then 1 else 0
  have hw (x y : X) : w x = w y := by
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq Γ x y
    simpa [w, mul_smul] using
      (Equiv.sum_comp (Equiv.mulRight g)
        (fun h : Γ => if h • x ∈ A then (1 : ℝ) else 0)).symm
  have hsum (g : Γ) :
      (∑ x : X, if g • x ∈ A then (1 : ℝ) else 0) = A.card := by
    calc
      _ = ∑ x : X, if x ∈ A then (1 : ℝ) else 0 :=
        Equiv.sum_comp (MulAction.toPerm g) _
      _ = _ := by simp
  have hall : (Fintype.card X : ℝ) * w b₀ =
      (Fintype.card Γ : ℝ) * (A.card : ℝ) := by
    calc
      _ = ∑ x : X, w b₀ := by simp
      _ = ∑ x : X, w x := Finset.sum_congr rfl (fun x _ => (hw x b₀).symm)
      _ = ∑ g : Γ, ∑ x : X, if g • x ∈ A then (1 : ℝ) else 0 :=
        Finset.sum_comm
      _ = _ := by simp_rw [hsum]; simp
  have htest : (B.card : ℝ) * w b₀ ≤ (Fintype.card Γ : ℝ) * M := by
    calc
      _ = ∑ b ∈ B, w b₀ := by simp
      _ = ∑ b ∈ B, w b := Finset.sum_congr rfl (fun b _ => (hw b b₀).symm)
      _ = ∑ g : Γ, ∑ b ∈ B, if g • b ∈ A then (1 : ℝ) else 0 :=
        Finset.sum_comm
      _ = ∑ g : Γ, ((B.filter (fun b => g • b ∈ A)).card : ℝ) := by simp
      _ ≤ ∑ _g : Γ, M := Finset.sum_le_sum (fun g _ => hbound g)
      _ = _ := by simp
  have hgpos : (0 : ℝ) < Fintype.card Γ := by exact_mod_cast Fintype.card_pos
  apply (mul_le_mul_iff_right₀ hgpos).mp
  calc
    (Fintype.card Γ : ℝ) * ((A.card : ℝ) * (B.card : ℝ)) =
        ((Fintype.card X : ℝ) * w b₀) * (B.card : ℝ) := by rw [hall]; ring
    _ = (Fintype.card X : ℝ) * ((B.card : ℝ) * w b₀) := by ring
    _ ≤ (Fintype.card X : ℝ) * ((Fintype.card Γ : ℝ) * M) :=
      mul_le_mul_of_nonneg_left htest (Nat.cast_nonneg _)
    _ = _ := by ring

variable {t D r : ℕ} {α : Type*} [DecidableEq α]

/-- The ground set of `t` ordered `D`-element blocks and `r` fixed elements. -/
abbrev BlockDomain (t D r : ℕ) := (Fin t × Fin D) ⊕ Fin r

/-- Choose the entry specified by a vector from each of the ordered blocks. -/
def blockGraphEmbedding (x : Fin t → Fin D) : Fin t ↪ BlockDomain t D r where
  toFun i := Sum.inl (i, x i)
  inj' := by
    intro i j h
    exact congrArg Prod.fst (Sum.inl.inj h)

/-- Include the fixed part of the transversal construction. -/
def blockRemainderEmbedding : Fin r ↪ BlockDomain t D r where
  toFun := Sum.inr
  inj' := Sum.inr_injective

/-- A vector becomes a set by selecting one point per block and adjoining
the common remainder. The embedding provides disjointness of all blocks. -/
def blockEncode (e : BlockDomain t D r ↪ α) (x : Fin t → Fin D) : Finset α :=
  ((Finset.univ.map (blockGraphEmbedding x)) ∪
    (Finset.univ.map blockRemainderEmbedding)).map e

@[simp]
theorem mem_blockEncode_inl (e : BlockDomain t D r ↪ α)
    (x : Fin t → Fin D) (i : Fin t) (d : Fin D) :
    e (Sum.inl (i, d)) ∈ blockEncode e x ↔ x i = d := by
  classical
  simp [blockEncode, blockGraphEmbedding, blockRemainderEmbedding]
  change (∃ a : Fin t, (Sum.inl (a, x a) : BlockDomain t D r) =
    Sum.inl (i, d)) ↔ x i = d
  simp

@[simp]
theorem mem_blockEncode_inr (e : BlockDomain t D r ↪ α)
    (x : Fin t → Fin D) (j : Fin r) :
    e (Sum.inr j) ∈ blockEncode e x := by
  classical
  simp [blockEncode, blockGraphEmbedding, blockRemainderEmbedding]

theorem blockEncode_injective (e : BlockDomain t D r ↪ α) :
    Function.Injective (blockEncode e) := by
  classical
  intro x y hxy
  funext i
  have hx : e (Sum.inl (i, x i)) ∈ blockEncode e x := by simp
  rw [hxy] at hx
  exact (mem_blockEncode_inl e y i (x i)).mp hx |>.symm

@[simp]
theorem card_blockEncode (e : BlockDomain t D r ↪ α)
    (x : Fin t → Fin D) : (blockEncode e x).card = t + r := by
  classical
  have hd : Disjoint (Finset.univ.map (blockGraphEmbedding (r := r) x))
      (Finset.univ.map (blockRemainderEmbedding (t := t) (D := D))) := by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hz
    obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hz'
    have heq := hi.trans hj.symm
    simp [blockGraphEmbedding, blockRemainderEmbedding] at heq
  simp [blockEncode, Finset.card_union_of_disjoint hd]

/-- A point occurring in two distinct members of a vector sunflower belongs
to every encoded member. This includes the common fixed remainder. -/
theorem blockEncode_pair_mem {k : ℕ} (e : BlockDomain t D r ↪ α)
    (x : Fin k → Fin t → Fin D) (hx : VectorPattern x)
    {i j : Fin k} (hij : i ≠ j) {v : α}
    (hi : v ∈ blockEncode e (x i)) (hj : v ∈ blockEncode e (x j)) :
    ∀ l, v ∈ blockEncode e (x l) := by
  classical
  obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hi
  rcases Finset.mem_union.mp hz with hz | hz
  · obtain ⟨c, _, rfl⟩ := Finset.mem_map.mp hz
    change e (Sum.inl (c, x i c)) ∈ blockEncode e (x j) at hj
    have hji : x j c = x i c := (mem_blockEncode_inl e (x j) c (x i c)).mp hj
    rcases hx c with hm | hd
    · intro l
      change e (Sum.inl (c, x i c)) ∈ blockEncode e (x l)
      exact (mem_blockEncode_inl e (x l) c (x i c)).mpr (hm l i)
    · exact (hij (hd hji.symm)).elim
  · obtain ⟨q, _, rfl⟩ := Finset.mem_map.mp hz
    intro l
    exact mem_blockEncode_inr e (x l) q

/-- Block transversals send vector sunflowers to ordinary set sunflowers. -/
theorem blockEncode_setPattern {k : ℕ} [Fintype α]
    (e : BlockDomain t D r ↪ α) (x : Fin k → Fin t → Fin D)
    (hx : VectorPattern x) : SetPattern (fun i => blockEncode e (x i)) := by
  classical
  refine ⟨Finset.univ.filter (fun v => ∀ i, v ∈ blockEncode e (x i)), ?_⟩
  intro i j hij
  ext v
  simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => blockEncode_pair_mem e x hx hij h.1 h.2,
    fun h => ⟨h i, h j⟩⟩

/-- Relabelling a block encoding composes its ground-set embedding. -/
theorem smul_blockEncode (g : Equiv.Perm α) (e : BlockDomain t D r ↪ α)
    (x : Fin t → Fin D) :
    g • blockEncode e x = blockEncode (e.trans g.toEmbedding) x := by
  classical
  simp [blockEncode, Finset.smul_finset_def, Finset.map_eq_image,
    Finset.image_image, Function.comp_def]

/-- Pulling a sunflower-free family back to a block-transversal cube gives
a vector-sunflower-free family. -/
theorem block_preimage_sunflowerFree {k : ℕ} [Fintype α]
    (e : BlockDomain t D r ↪ α) (F : Finset (Finset α))
    (hF : SetSunflowerFree k F) :
    VectorSunflowerFree k
      (Finset.univ.filter (fun x : Fin t → Fin D => blockEncode e x ∈ F)) := by
  classical
  intro x hx hinj hpat
  exact hF (fun i => blockEncode e (x i))
    (fun i => (Finset.mem_filter.mp (hx i)).2)
    ((blockEncode_injective e).comp hinj) (blockEncode_setPattern e x hpat)

/-- The vector estimate bounds every translated transversal cube, including
the zero-coordinate case, where the cube contains just one set. -/
theorem card_block_preimage_le {k : ℕ} [Fintype α]
    (C : ℝ)
    (hvec : ∀ n, 1 ≤ n → ∀ V : Finset (Fin n → Fin D),
      VectorSunflowerFree k V → (V.card : ℝ) ≤ C ^ n)
    (e : BlockDomain t D r ↪ α) (F : Finset (Finset α))
    (hF : SetSunflowerFree k F) :
    ((Finset.univ.filter
      (fun x : Fin t → Fin D => blockEncode e x ∈ F)).card : ℝ) ≤ C ^ t := by
  classical
  by_cases ht : 1 ≤ t
  · exact hvec t ht _ (block_preimage_sunflowerFree e F hF)
  · have ht0 : t = 0 := by omega
    subst t
    have h := card_vector_family_le
      (Finset.univ.filter (fun x : Fin 0 → Fin D => blockEncode e x ∈ F))
    norm_num only [pow_zero] at h ⊢
    exact_mod_cast h

/-- The permutation-averaging estimate for a fixed layer and a fixed
collection of disjoint blocks. The statement avoids division. -/
theorem layer_card_mul_pow_le {k N : ℕ}
    (C : ℝ)
    (hvec : ∀ n, 1 ≤ n → ∀ V : Finset (Fin n → Fin D),
      VectorSunflowerFree k V → (V.card : ℝ) ≤ C ^ n)
    (e : BlockDomain t D r ↪ Fin N) (F : Finset (Finset (Fin N)))
    (hF : SetSunflowerFree k F) :
    ((F.filter (fun S => S.card = t + r)).card : ℝ) * (D : ℝ) ^ t ≤
      (Nat.choose N (t + r) : ℝ) * C ^ t := by
  classical
  let X := Set.powersetCard (Fin N) (t + r)
  let A : Finset X := Finset.univ.filter (fun S => S.val ∈ F)
  let φ : (Fin t → Fin D) → X := fun x =>
    ⟨blockEncode e x, card_blockEncode e x⟩
  have hφ : Function.Injective φ := by
    intro x y h
    exact blockEncode_injective e (congrArg Subtype.val h)
  let B : Finset X := Finset.univ.image φ
  let : MulAction.IsPretransitive (Equiv.Perm (Fin N)) X :=
    Set.powersetCard.isPretransitive
  have hB : B.card = D ^ t := by
    simp [B, Finset.card_image_of_injective _ hφ]
  have hA : A.card = (F.filter (fun S => S.card = t + r)).card := by
    apply Finset.card_bij (fun S _ => S.val)
    · intro S hS
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hS).2, S.property⟩
    · intro S _ T _ hST
      exact Subtype.ext hST
    · intro S hS
      refine ⟨⟨S, (Finset.mem_filter.mp hS).2⟩, ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hS).1⟩
  have hX : Fintype.card X = Nat.choose N (t + r) := by
    change Fintype.card (Set.powersetCard (Fin N) (t + r)) = _
    rw [← Nat.card_eq_fintype_card, Set.powersetCard.card]
    simp
  have hbound (g : Equiv.Perm (Fin N)) :
      ((B.filter (fun S => g • S ∈ A)).card : ℝ) ≤ C ^ t := by
    have hmem (x : Fin t → Fin D) :
        g • φ x ∈ A ↔ blockEncode (e.trans g.toEmbedding) x ∈ F := by
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
      change g • blockEncode e x ∈ F ↔ _
      rw [smul_blockEncode]
    have heq : (B.filter (fun S => g • S ∈ A)).card =
        (Finset.univ.filter (fun x : Fin t → Fin D =>
          blockEncode (e.trans g.toEmbedding) x ∈ F)).card := by
      simp only [B, Finset.filter_image, Finset.card_image_of_injective _ hφ]
      congr 1
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmem]
    rw [heq]
    exact card_block_preimage_le C hvec (e.trans g.toEmbedding) F hF
  have hcount := transitive_action_double_count A B (C ^ t) hbound
  rw [hA, hB, hX, Nat.cast_pow] at hcount
  exact hcount

/-- The layer estimate in Proposition 8. The exponent is the maximum number
of `D`-element blocks that fit alongside a fixed part in an `s`-element set. -/
theorem layer_card_le {k D N s : ℕ}
    (hD : 2 ≤ D) (hs : s ≤ N) (C : ℝ) (_hC : 1 ≤ C)
    (hvec : ∀ n, 1 ≤ n → ∀ V : Finset (Fin n → Fin D),
      VectorSunflowerFree k V → (V.card : ℝ) ≤ C ^ n)
    (F : Finset (Finset (Fin N))) (hF : SetSunflowerFree k F) :
    ((F.filter (fun S => S.card = s)).card : ℝ) ≤
      (Nat.choose N s : ℝ) * (C / (D : ℝ)) ^ (min s ((N - s) / (D - 1))) := by
  classical
  let t := min s ((N - s) / (D - 1))
  have hts : t ≤ s := min_le_left _ _
  have htdiv : t ≤ (N - s) / (D - 1) := min_le_right _ _
  have hDp : 0 < D - 1 := by omega
  have hmul : t * (D - 1) ≤ N - s := (Nat.le_div_iff_mul_le hDp).mp htdiv
  have hsize : t * D + (s - t) ≤ N := by
    have hd : D - 1 + 1 = D := by omega
    have hst := Nat.sub_add_cancel hts
    have hns := Nat.sub_add_cancel hs
    nlinarith
  obtain ⟨e⟩ : Nonempty (BlockDomain t D (s - t) ↪ Fin N) :=
    Function.Embedding.nonempty_of_card_le (by simpa [BlockDomain] using hsize)
  have hcount := layer_card_mul_pow_le C hvec e F hF
  have hsr : t + (s - t) = s := Nat.add_sub_of_le hts
  rw [hsr] at hcount
  have hpow : (0 : ℝ) < (D : ℝ) ^ t := pow_pos (by exact_mod_cast (by omega : 0 < D)) _
  have h := (le_div_iff₀ hpow).mpr hcount
  simpa only [div_pow, mul_div_assoc] using h

/-- **Vector-to-set reduction** (Proposition 8 of the manuscript).
A vector bound with base `C < D` gives an exponential saving for families
of subsets, with the explicit prefactor and exponential base stated here. -/
theorem vector_to_set_bound {k D : ℕ} (_hk : 3 ≤ k) (hD : 2 ≤ D)
    (C : ℝ) (hC : 1 ≤ C) (hCD : C < (D : ℝ))
    (hvec : ∀ n, 1 ≤ n → ∀ V : Finset (Fin n → Fin D),
      VectorSunflowerFree k V → (V.card : ℝ) ≤ C ^ n)
    {N : ℕ} (_hN : 1 ≤ N) (F : Finset (Finset (Fin N)))
    (hF : SetSunflowerFree k F) :
    (F.card : ℝ) ≤ (1 + (C / (D : ℝ))⁻¹) *
      (1 + (C / (D : ℝ)) ^ (1 / ((D : ℝ) - 1))) ^ N := by
  have hD0 : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hC0 : 0 < C := lt_of_lt_of_le zero_lt_one hC
  exact card_le_from_layer_bounds D N hD (C / (D : ℝ))
    (div_pos hC0 hD0) ((div_lt_one hD0).mpr hCD).le F
    (fun s hs => layer_card_le hD hs C hC hvec F hF)

end

end Sunflower
