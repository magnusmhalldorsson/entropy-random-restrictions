import PinnedClique

/-!
# Spectral test and all input-column bounds on the same law

Although one can sum the discrepancy inequalities directly, the clique
also satisfies the matrix tests of the general theorem. The row norm
proves stability. The column bound uses the largest column of the inverse.
-/

noncomputable section
open scoped Matrix.Norms.Operator
open Finset Block LocalComparison SpectralInverse

namespace SpectralInverse

variable {C : Type*} [Fintype C] [DecidableEq C] {T : C → C → ℝ} {η : ℝ}

theorem stable_of_rows [Nonempty C] (hT : ∀ i j, 0 ≤ T i j)
    (hr : ∀ i, ∑ j, T i j ≤ η) (hη : 2*η < 1) : Stable T := by
  refine lt_of_le_of_lt (spectrum.spectralRadius_le_nnnorm (𝕜 := ℂ) (doubled T)) ?_
  rw [← ENNReal.coe_one, ENNReal.coe_lt_coe, Matrix.linfty_opNNNorm_def]
  apply (Finset.sup_lt_iff (show (⊥ : NNReal) < 1 from zero_lt_one)).mpr
  intro i _
  rw [← NNReal.coe_lt_coe, NNReal.coe_sum, NNReal.coe_one]
  simp only [doubled, Matrix.of_apply, coe_nnnorm, Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (hT i _)), ← mul_sum]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hr i) (by norm_num)) hη

theorem series_col_bound (hs : Stable T) (hT : ∀ i j, 0 ≤ T i j)
    (hc : ∀ j, ∑ i, T i j ≤ η) (hη : 2*η < 1) (d : C) :
    ∑ i, series T i d ≤ 1/(1-2*η) := by
  let M (j : C) := ∑ i, series T i j
  obtain ⟨j,_,hj⟩ := exists_max_image univ M ⟨d,mem_univ _⟩
  have hM : 0 ≤ M j := sum_nonneg fun i _ => series_nonneg T hT hs i j
  have e : M j = 1 + 2 * ∑ k, M k * T k j := by
    have eh := sum_congr (s₁:=univ) rfl (fun i _ => series_eq T hs i j)
    rw [sum_add_distrib, ← mul_sum, sum_comm (f := fun i k => series T i k * T k j)] at eh
    simpa only [M, sum_ite_eq', mem_univ, if_true, ← sum_mul] using eh
  have hh : ∑ k, M k * T k j ≤ M j * η := by
    refine (sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hj k (mem_univ k)) (hT k j)).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (hc j) hM
  refine (hj d (mem_univ d)).trans ((le_div_iff₀ (sub_pos.mpr hη)).mpr ?_)
  linarith only [e,hh]
end SpectralInverse

namespace Block.Tests
variable {Ω B A C : Type*} [Fintype Ω] [Fintype B] [DecidableEq B]
  [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C]
  {π : Ω → ℝ} {v : B → Ω → A} {D : Cells B A C} (t : Tests D v π)
  {η ζ W : ℝ}

theorem caps_of_columns (hs : Stable t.T) (hc : ∀ j, ∑ i, t.T i j ≤ η)
    (hU : ∀ d, ∑ i, t.U₀ i d ≤ ζ) (hη : 2*η < 1) (hζ : 0 ≤ ζ)
    (hW : 1+1/t.s + 2*ζ*factor t.s t.K/(1-2*η) ≤ W) :
    t.Caps univ (fun _ => W) := by
  have hf : 0 ≤ factor t.s t.K := by
    have h₁ := t.s0
    have h₂ : 0 < t.K := lt_of_lt_of_le zero_lt_one t.K1
    unfold factor
    positivity
  have hh := sub_pos.mpr hη
  refine ⟨hs,fun j => ?_,fun d => ?_⟩
  · rw [if_pos (mem_univ _)]
    exact (le_add_of_nonneg_right (by positivity)).trans hW
  · rw [if_pos (mem_univ _)]
    refine le_trans (add_le_add le_rfl ?_) hW
    have hc' := series_col_bound hs t.T_nonneg hc hη d
    have hN : ∀ i, 0 ≤ series t.T i d := fun i => series_nonneg _ t.T_nonneg hs i d
    have hp := (col_mass t.U₀ (fun i => series t.T i d) hU hN).trans
      (mul_le_mul_of_nonneg_left hc' hζ)
    unfold extra
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 2 * factor t.s t.K)).trans_eq ?_
    ring
end Block.Tests

namespace CliqueBounds.Bounds
variable {Ω V : Type} [Fintype Ω] [Fintype V] [DecidableEq V]
  {v : V → Ω → V} {π ν : Ω → ℝ} {S : Finset V} {R n : ℝ}
  {c : V → V → Finset V → V → (V → Option V) → ℝ}
  (bds : Bounds v π n R c)

theorem small_row (d : V × V) : ∑ z, bds.test.T d z ≤ 3000/R := by
  unfold Tests.T
  rw [← mul_sum]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by norm_num : (0:ℝ) ≤ 2+16*16))
    (bds.scale (d.2,d.1))
  change (∑ z, L n R d z) ≤ _
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, sum_comm]
  exact le_of_eq (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by simp only [L,eq_comm])

theorem stable : Stable bds.test.T := by
  haveI : Nonempty V := Fintype.card_pos_iff.mp
    (by exact_mod_cast (show 0 < (Fintype.card V : ℝ) by rw [bds.size]; exact bds.size_pos))
  exact stable_of_rows bds.test.T_nonneg bds.small_row (bds.large_enough.trans_lt (by norm_num))

theorem caps : bds.test.Caps univ (fun _ => 150000) :=
  bds.test.caps_of_columns bds.stable bds.small_T bds.small_U
    (bds.large_enough.trans_lt (by norm_num)) (div_nonneg (by norm_num) bds.pos.le) bds.constant

theorem pinned_caps (hπ : ∀ x, 0 ≤ π x) (hp : Global.Pin v π S ν) :
    (bds.pinnedTest hπ hp).Caps univ (fun _ => 150000) := by
  exact bds.caps

end CliqueBounds.Bounds
