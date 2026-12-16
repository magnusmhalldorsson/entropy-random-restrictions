import SIUpper
import SITilt
import Pinned

/-! # Comparing pinned and tilted marginals to their reference laws -/
noncomputable section
namespace SpectralEntropy
open Finset EntropyBridge
variable {Ω ι X : Type} [Fintype Ω] [Fintype ι] [Fintype X] [DecidableEq ι] [DecidableEq X]
  {π σ : Ω → ℝ} {S U : Finset ι} {v : ι → Ω → X} {K : ℝ}

lemma exterior_indicator (hp : ∀ x, 0 ≤ π x) (hd : Dominated v S π K)
    {i} (hi : i ∈ S) (a : X) (R : (ι → Option X) → ℝ) (hR : ∀ z, 0 ≤ R z) :
    (∑ x with v i x = a, π x * R (outside v {i} x)) ≤
      K * marginal (v i) π a * ∑ x, π x * R (outside v {i} x) := by
  have h := exterior_test hp hd i hi (fun b => if b = a then 1 else 0)
    (by intro b; dsimp only; split <;> norm_num) R hR
  simpa [sum_filter, mul_ite, ite_mul] using h

theorem pin_ratio (hp : ∀ x, 0 ≤ π x) (hd : Dominated v S π K)
    (hpin : Global.Pin v π U σ) (hu : U ⊆ S) (i) (hi : i ∈ U) (a : X) :
    marginal (v i) σ a ≤ K * marginal (v i) π a := by
  obtain ⟨y,hy,rfl⟩ := hpin
  let R := fun z : ι → Option X => if (fun j => if j ∈ U then none else z j) = y
    then (1 : ℝ) else 0
  have hr (x) : R (outside v {i} x) = if outside v U x = y then 1 else 0 := by
    unfold R
    rw [show (fun j => if j ∈ U then none else outside v {i} x j) = outside v U x from
      congrFun (Global.project_outside v (singleton_subset_iff.mpr hi)) x]
  have he := exterior_indicator hp hd (hu hi) a R (by intro z; unfold R; split <;> norm_num)
  simp_rw [hr] at he
  rw [marginal_given, div_le_iff₀ hy]
  simpa only [marginal, sum_filter, mul_ite, mul_one, mul_zero, Prod.mk.injEq,
    ite_and, and_comm] using he

theorem tilt_ratio (hp : ∀ x, 0 ≤ π x) (hn : ∑ x, π x = 1)
    (hd : Dominated v U π K) (hk : 1 ≤ K) (h : ι → X → ℝ)
    (hh : ∀ i ∈ S, ∀ a, |h i a| ≤ 1) (hu : U ⊆ S)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (m : ℝ)
    (i : ι) (hi : i ∈ U) (a : X) :
    marginal (v i) (tilt π (fun x => t * (obs v S h x - m))) a ≤
      Real.exp 2 * K * marginal (v i) π a := by
  let F := fun x => t * (obs v S h x - m)
  let R := fun z : ι → Option X =>
    Real.exp (t * ((∑ j ∈ S.erase i, (z j).elim (0 : ℝ) (h j)) - m) - 1)
  have he (x) :
      R (outside v {i} x) ≤ Real.exp (F x) ∧
      Real.exp (F x) ≤ Real.exp 2 * R (outside v {i} x) := by
    have hm : (∑ j ∈ S.erase i, (outside v {i} x j).elim (0 : ℝ) (h j)) =
        obs v (S.erase i) h x := by
      apply sum_congr rfl
      intro j hj
      simp [outside, (mem_erase.mp hj).1]
    have hs : obs v S h x = h i (v i x) + obs v (S.erase i) h x :=
      (add_sum_erase _ (fun j => h j (v j x)) (hu hi)).symm
    unfold R F
    rw [hm, hs, ← Real.exp_add, Real.exp_le_exp, Real.exp_le_exp]
    obtain ⟨h₁,h₂⟩ := abs_le.mp (hh i (hu hi) (v i x))
    constructor <;> nlinarith
  have hr := exterior_indicator hp hd hi a R (fun _ => (Real.exp_pos _).le)
  have hw : (∑ x, π x * R (outside v {i} x)) ≤ partition π F :=
    sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (he x).1 (hp x)
  have hm : 0 ≤ marginal (v i) π a := sum_nonneg fun x _ => hp x
  change (∑ x with v i x = a, π x * Real.exp (F x) / partition π F) ≤ _
  simp only [div_eq_mul_inv, ← sum_mul]
  rw [← div_eq_mul_inv, div_le_iff₀ (partition_pos hp hn F)]
  calc
    _ ≤ Real.exp 2 * (∑ x with v i x = a, π x * R (outside v {i} x)) := by
      rw [mul_sum]
      refine sum_le_sum fun x _ => ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (he x).2 (hp x)
    _ ≤ Real.exp 2 * (K * marginal (v i) π a * partition π F) :=
      mul_le_mul_of_nonneg_left (hr.trans (mul_le_mul_of_nonneg_left hw
        (mul_nonneg (by linarith) hm))) (Real.exp_pos _).le
    _ = _ := by ring
end SpectralEntropy
