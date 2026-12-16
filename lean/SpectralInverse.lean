import Mathlib.Analysis.Matrix
import Mathlib.Analysis.Normed.Algebra.GelfandFormula

/-!
# Spectral radius test for Proposition 4

The spectral radius is taken on the complexification of the real matrix
2T. Gelfand's formula bounds all sufficiently high powers by a geometric
sequence, so the series converges even if the original row sums are large.
Taking real parts gives the non-negative inverse used by the comparison.
-/

noncomputable section
namespace SpectralInverse
open scoped Matrix.Norms.Operator
open Filter Topology

/-- No bound on the norm of the first power is assumed. -/
theorem summable_powers {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] (X : A) (h : spectralRadius ℂ X < 1) :
    Summable (fun n : ℕ => X ^ n) := by
  obtain ⟨r, hr, hr1⟩ := exists_between h
  have hf : r ≠ ⊤ := (hr1.trans ENNReal.one_lt_top).ne
  have hr' : r.toReal < 1 := by
    simpa using (ENNReal.toReal_lt_toReal hf ENNReal.one_ne_top).2 hr1
  apply Summable.of_norm_bounded_eventually_nat
    (summable_geometric_of_lt_one ENNReal.toReal_nonneg hr')
  filter_upwards [(spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius X).eventually_lt_const hr,
    eventually_gt_atTop (0 : ℕ)] with n hn hn'
  rw [← ENNReal.ofReal_toReal hf, ENNReal.ofReal_lt_ofReal_iff', one_div] at hn
  have hh := pow_le_pow_left₀ (Real.rpow_nonneg (norm_nonneg _) _) hn.1.le n
  rwa [Real.rpow_inv_natCast_pow (norm_nonneg _) hn'.ne'] at hh

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def doubled (T : ι → ι → ℝ) : Matrix ι ι ℂ :=
  Matrix.of (fun i j => ((2 * T i j : ℝ) : ℂ))

/-- The spectral radius assumption of Section 2. -/
def Stable (T : ι → ι → ℝ) : Prop := spectralRadius ℂ (doubled T) < 1

omit [DecidableEq ι] in
theorem real_product (T : ι → ι → ℝ) (X : Matrix ι ι ℂ) (i j : ι) :
    ((X * doubled T) i j).re = 2 * ∑ k, (X i k).re * T k j := by
  rw [Matrix.mul_apply, Complex.re_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [doubled, Matrix.of_apply, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero]
  exact mul_left_comm _ _ _

theorem power_nonneg (T : ι → ι → ℝ) (hT : ∀ i j, 0 ≤ T i j)
    (n : ℕ) (i j : ι) : 0 ≤ ((doubled T ^ n) i j).re := by
  induction n generalizing j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split <;> simp
  | succ n ih =>
    rw [pow_succ, real_product]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ =>
      mul_nonneg (ih k) (hT k j))

def series (T : ι → ι → ℝ) (i j : ι) : ℝ :=
  ((∑' n : ℕ, doubled T ^ n) i j).re

theorem series_nonneg (T : ι → ι → ℝ) (hT : ∀ i j, 0 ≤ T i j) (hs : Stable T)
    (i j : ι) : 0 ≤ series T i j := by
  have hlim := (summable_powers (doubled T) hs).hasSum.tendsto_sum_nat
  have hc : Continuous (fun X : Matrix ι ι ℂ => (X i j).re) :=
    Complex.continuous_re.comp (continuous_id.matrix_elem i j)
  refine le_of_tendsto_of_tendsto' tendsto_const_nhds ((hc.tendsto _).comp hlim) ?_
  intro n
  change 0 ≤ ((∑ k ∈ Finset.range n, doubled T ^ k) i j).re
  rw [Matrix.sum_apply, Complex.re_sum]
  exact Finset.sum_nonneg fun k _ => power_nonneg T hT k i j

theorem series_eq (T : ι → ι → ℝ) (hs : Stable T) (i j : ι) :
    series T i j = (if i = j then 1 else 0) + 2 * ∑ k, series T i k * T k j := by
  have hh := summable_powers (doubled T) hs
  have he : (∑' n : ℕ, doubled T ^ n) = 1 + (∑' n : ℕ, doubled T ^ n) * doubled T := by
    simpa only [pow_zero, pow_succ, hh.tsum_mul_right] using hh.tsum_eq_zero_add
  unfold series
  conv_lhs => rw [he]
  rw [Matrix.add_apply, Complex.add_re, Matrix.one_apply, real_product]
  split <;> simp

/-- The matrix constructed above agrees with the usual real inverse. -/
theorem eq_inverse (T : ι → ι → ℝ) (hs : Stable T) :
    (1 - Matrix.of (fun i j => 2 * T i j))⁻¹ = Matrix.of (series T) := by
  apply Matrix.inv_eq_left_inv
  rw [mul_sub, mul_one]
  ext i j
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.of_apply, mul_left_comm (series T i _) 2, ← Finset.mul_sum]
  exact sub_eq_of_eq_add (series_eq T hs i j)

theorem exists_inverse (T : ι → ι → ℝ) (hT : ∀ i j, 0 ≤ T i j) (hs : Stable T) :
    ∃ N : ι → ι → ℝ, (∀ i j, 0 ≤ N i j) ∧
      (∀ i j, N i j = (if i = j then 1 else 0) + 2 * ∑ k, N i k * T k j) :=
  ⟨series T, series_nonneg T hT hs, series_eq T hs⟩

end SpectralInverse
