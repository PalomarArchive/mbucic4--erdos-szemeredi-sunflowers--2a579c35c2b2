module

public import Sunflower.Basic

@[expose] public section

open scoped BigOperators Topology
open Finset Filter

namespace Sunflower

/-- The full Boolean cube contains the empty set and any `k-1` singletons as a
`k`-sunflower. Consequently, a sunflower-free family omits at least one set. -/
theorem strict_card_set_family_lt_pow {k N : ℕ} (hk : 3 ≤ k) (hN : k-1 ≤ N)
    (F : Finset (Finset (Fin N))) (hF : SetSunflowerFree k F) :
    F.card < 2^N := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hmN : m ≤ N := by omega
  let x : Fin (m+1) → Finset (Fin N) :=
    Fin.cons ∅ (fun i : Fin m => {i.castLE hmN})
  have hxinj : Function.Injective x := by
    apply Fin.cons_injective_of_injective
    · rintro ⟨i, hi⟩
      exact singleton_ne_empty _ hi
    · intro i j hij
      apply Fin.ext
      exact congrArg (fun z : Fin N => z.val) (singleton_injective hij)
  have hpat : SetPattern x := by
    refine ⟨∅, ?_⟩
    intro i j hij
    cases i using Fin.cases with
    | zero => simp [x]
    | succ i =>
      cases j using Fin.cases with
      | zero => simp [x]
      | succ j =>
        have hij' : i ≠ j := by intro he; subst j; exact hij rfl
        have hcast : i.castLE hmN ≠ j.castLE hmN := by
          intro he
          apply hij'
          apply Fin.ext
          exact congrArg (fun z : Fin N => z.val) he
        simp [x, hcast]
  have hneq : F ≠ univ := by
    intro heq
    apply hF x (by intro i; simp [heq]) hxinj
    exact hpat
  have hcard : F.card < (univ : Finset (Finset (Fin N))).card :=
    card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ F, hneq⟩)
  simpa using hcard

namespace Absorption

/-- The exponential base corresponding to the strict integer bound `2^n-1`. -/
noncomputable def smallBase (n : ℕ) : ℝ := ((2 : ℝ)^n - 1)^((n : ℝ)⁻¹)

lemma smallBase_nonneg (n : ℕ) : 0 ≤ smallBase n :=
  Real.rpow_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num))) _

lemma smallBase_lt_two (n : ℕ) : smallBase n < 2 := by
  by_cases hn : n = 0
  · subst n
    norm_num [smallBase]
  · have hnpos : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hnonneg : 0 ≤ (2 : ℝ)^n - 1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
    apply (Real.rpow_inv_lt_iff_of_pos hnonneg (by norm_num : (0:ℝ) ≤ 2) hnpos).mpr
    rw [Real.rpow_natCast]
    linarith

lemma smallBase_pow {n : ℕ} (hn : n ≠ 0) :
    (smallBase n)^n = (2 : ℝ)^n - 1 := by
  exact Real.rpow_inv_natCast_pow
    (sub_nonneg.mpr (one_le_pow₀ (by norm_num))) hn

end Absorption

/-- A prefactor-three exponential bound and strictness on each finite Boolean
cube imply the literal Erdős–Szemerédi statement with no prefactor. -/
theorem absorb_prefactor {k : ℕ} (hk : 3 ≤ k) {b : ℝ} (hbpos : 0 < b) (hb : b < 2)
    (hbound : ∀ N : ℕ, 1 ≤ N → ∀ F : Finset (Finset (Fin N)),
      SetSunflowerFree k F → (F.card : ℝ) ≤ 3 * b^N) :
    ∃ c : ℝ, 0 < c ∧ c < 2 ∧
      ∀ N : ℕ, k-1 ≤ N → ∀ F : Finset (Finset (Fin N)),
        SetSunflowerFree k F → (F.card : ℝ) ≤ c^N := by
  classical
  let c0 : ℝ := (b+2)/2
  have hc0pos : 0 < c0 := by dsimp [c0]; linarith
  have hbc0 : b < c0 := by dsimp [c0]; linarith
  have hc0two : c0 < 2 := by dsimp [c0]; linarith
  have hrpos : 0 ≤ b/c0 := le_of_lt (div_pos hbpos hc0pos)
  have hrone : b/c0 < 1 := (div_lt_one hc0pos).mpr hbc0
  have ht : Tendsto (fun n : ℕ => (3 : ℝ) * (b/c0)^n) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hrpos hrone).const_mul (3 : ℝ)
  have he : ∀ᶠ n : ℕ in atTop, 3 * (b/c0)^n < 1 :=
    ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  obtain ⟨M, hM⟩ := eventually_atTop.mp he
  let s : Finset ℝ := insert c0 ((range M).image Absorption.smallBase)
  have hs : s.Nonempty := by exact ⟨c0, mem_insert_self _ _⟩
  let c : ℝ := s.max' hs
  have hc0c : c0 ≤ c := le_max' s c0 (mem_insert_self _ _)
  have hcpos : 0 < c := lt_of_lt_of_le hc0pos hc0c
  have hctwo : c < 2 := by
    apply (max'_lt_iff s hs).mpr
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact hc0two
    · obtain ⟨n, hn, rfl⟩ := mem_image.mp hz
      exact Absorption.smallBase_lt_two n
  refine ⟨c, hcpos, hctwo, ?_⟩
  intro N hN F hF
  by_cases hNM : M ≤ N
  · have hratio : (3 * b^N) / c0^N ≤ 1 := by
      simpa only [div_pow, mul_div_assoc] using (hM N hNM).le
    have hlarge : 3 * b^N ≤ c0^N := by
      have := (div_le_iff₀ (pow_pos hc0pos N)).mp hratio
      simpa using this
    exact (hbound N (by omega) F hF).trans
      (hlarge.trans (pow_le_pow_left₀ hc0pos.le hc0c N))
  · have hsmall : Absorption.smallBase N ≤ c := by
      apply le_max' s
      apply mem_insert_of_mem
      exact mem_image.mpr ⟨N, mem_range.mpr (by omega), rfl⟩
    have hnat : F.card + 1 ≤ 2^N :=
      Nat.add_one_le_iff.mpr (strict_card_set_family_lt_pow hk hN F hF)
    have hreal : (F.card : ℝ) + 1 ≤ (2 : ℝ)^N := by exact_mod_cast hnat
    have hroot : (Absorption.smallBase N)^N = (2 : ℝ)^N-1 :=
      Absorption.smallBase_pow (by omega)
    calc
      (F.card : ℝ) ≤ (2 : ℝ)^N - 1 := by linarith
      _ = (Absorption.smallBase N)^N := hroot.symm
      _ ≤ c^N := pow_le_pow_left₀ (Absorption.smallBase_nonneg N) hsmall N

end Sunflower
