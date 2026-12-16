import SIBase

/-! # The exponential tilt and the bounded moment estimate -/
noncomputable section
namespace SpectralEntropy
open EntropyBridge Finset

variable {Ω : Type} [Fintype Ω] {π : Ω → ℝ}

def partition (π : Ω → ℝ) (f : Ω → ℝ) : ℝ := ∑ x, π x * Real.exp (f x)

def tilt (π : Ω → ℝ) (f : Ω → ℝ) (x : Ω) : ℝ := π x * Real.exp (f x) / partition π f

lemma partition_pos (hp : ∀ x, 0 ≤ π x) (hn : ∑ x, π x = 1) (f : Ω → ℝ) :
    0 < partition π f := by
  have hs : ∃ x, 0 < π x := by
    by_contra! h
    have := sum_nonpos (s := univ) fun x _ => h x
    linarith
  obtain ⟨x,hx⟩ := hs
  exact lt_of_lt_of_le (mul_pos hx (Real.exp_pos _))
    (single_le_sum (f := fun y => π y * Real.exp (f y))
      (fun y _ => mul_nonneg (hp y) (Real.exp_pos _).le) (mem_univ x))

lemma tilt_norm (hp : ∀ x, 0 ≤ π x) (hn : ∑ x, π x = 1) (f : Ω → ℝ) :
    ∑ x, tilt π f x = 1 := by
  simp only [tilt, div_eq_mul_inv, ← sum_mul]
  exact mul_inv_cancel₀ (partition_pos hp hn f).ne'

lemma tilt_support (hp : ∀ x, 0 ≤ π x) (hn : ∑ x, π x = 1) (f : Ω → ℝ) :
    Supported (tilt π f) π := by
  refine ⟨fun x => div_nonneg (mul_nonneg (hp x) (Real.exp_pos _).le)
    (partition_pos hp hn _).le, hp, ?_⟩
  intro x hx
  rcases (hp x).eq_or_lt with h|h
  · simp [tilt, ← h] at hx
  · exact h

lemma tilt_identity (hp : ∀ x, 0 ≤ π x) (hn : ∑ x, π x = 1) (f : Ω → ℝ) :
    logMoment π f = expect (tilt π f) f - kl (tilt π f) π := by
  have hz := partition_pos hp hn f
  have he (x) : tilt π f x * Real.log (tilt π f x / π x) =
      tilt π f x * (f x - logMoment π f) := by
    rcases (hp x).eq_or_lt with h|h
    · simp [tilt, ← h]
    have ht : tilt π f x / π x = Real.exp (f x) / partition π f := by
      unfold tilt
      field_simp
    rw [ht, Real.log_div (Real.exp_pos _).ne' hz.ne', Real.log_exp]
    rfl
  unfold kl expect
  simp_rw [he, mul_sub]
  rw [sum_sub_distrib, ← sum_mul, tilt_norm hp hn, one_mul]
  ring

lemma square_bound {b d y t : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) (h : y^2 ≤ b*d) :
    t*y - d ≤ b*t^2/4 := by
  rcases hd.eq_or_lt with he|he
  · subst d
    have hy : y = 0 := by nlinarith
    rw [hy, mul_zero, sub_zero]
    positivity
  apply le_of_mul_le_mul_right _ he
  nlinarith [sq_nonneg (t*y - 2*d), mul_le_mul_of_nonneg_left h (sq_nonneg t)]

end SpectralEntropy
