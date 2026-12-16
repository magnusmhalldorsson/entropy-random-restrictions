import SIChain
import SIChi
import SIRatio

/-! # Bounding the sum of the one-step costs by spectral independence
Apply the variance hypothesis to the sum of the marginal density ratios
minus one. Its covariance with H gives all expected prediction increments
at once. Only reference-law variances appear in this argument. -/
noncomputable section
namespace SpectralEntropy
open Finset EntropyBridge SmallTests
variable {Ω ι X : Type} [Fintype Ω] [Fintype ι] [Fintype X] [DecidableEq ι] [DecidableEq X]
  {π ν μ σ : Ω → ℝ} {S U : Finset ι} {v : ι → Ω → X} {K T : ℝ}

def Spectral (v : ι → Ω → X) (U : Finset ι) (σ : Ω → ℝ) (T : ℝ) : Prop :=
  ∀ g : ι → X → ℝ, var σ (obs v U g) ≤ T * ∑ i ∈ U, var σ (g i ∘ v i)

def ratio (σ ν : Ω → ℝ) (f : Ω → X) (a : X) :=
  marginal f ν a / marginal f σ a - 1

lemma ratio_cov (hs : Supported ν σ) (hn : ∑ x, ν x = 1) (hp : ∑ x, σ x = 1)
    (H : Ω → ℝ) (f : Ω → X) :
    cov σ H (ratio σ ν f ∘ f) =
      (∑ a, marginal f ν a * Reveal.predict σ H f a) - expect σ H := by
  have hm (a) : marginal f σ a * ratio σ ν f a = marginal f ν a - marginal f σ a := by
    unfold ratio
    rcases ((hs.map f).right a).eq_or_lt with he|he
    · have hz : marginal f ν a = 0 := le_antisymm
        (not_lt.mp fun h => ((hs.map f).support a h).ne he) ((hs.map f).left a)
      simp [hz, ← he]
    · rw [mul_sub, mul_div_cancel₀ _ he.ne', mul_one]
  have hz : (∑ x, σ x * ratio σ ν f (f x)) = 0 := by
    rw [← marginal_test f σ (ratio σ ν f)]
    simp_rw [hm, sum_sub_distrib, marginal_sum, hn, hp, sub_self]
  unfold cov
  simp only [Function.comp_apply, hz, mul_zero, sub_zero]
  have h₁ : expect σ H = ∑ a, marginal f σ a * Reveal.predict σ H f a := by
    simp_rw [Reveal.fibre_average hs.right, sum_fiberwise]
    rfl
  rw [h₁, ← sum_sub_distrib, ← sum_fiberwise univ f
      (fun x => σ x * (H x * ratio σ ν f (f x)))]
  refine sum_congr rfl fun a _ => ?_
  rw [← sub_mul, ← hm, mul_right_comm, Reveal.fibre_average hs.right, sum_mul]
  exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2, mul_assoc]

omit [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X] in
lemma cov_sum (σ H : Ω → ℝ) (g : ι → X → ℝ) :
    cov σ H (obs v U g) = ∑ i ∈ U, cov σ H (g i ∘ v i) := by
  simp only [cov, obs, Function.comp_apply, mul_sum, sum_sub_distrib]
  rw [sum_comm, sum_comm (s := univ) (t := U)]

omit [Fintype ι] [DecidableEq ι] in
lemma var_le_energy (hs : Spectral v U σ T) (ht : 0 ≤ T) (g : ι → X → ℝ) :
    var σ (obs v U g) ≤ T * energy v U σ g := by
  refine (hs g).trans (mul_le_mul_of_nonneg_left (sum_le_sum ?_) ht)
  intro i _
  rw [marginal_test (v i) σ (fun a => (g i a)^2)]
  exact sub_le_self _ (sq_nonneg _)

omit [Fintype X] in
lemma var_free (hp : Global.Pin v μ U σ) (hσ : ∀ x, 0 ≤ σ x)
    (hu : U ⊆ S) (g : ι → X → ℝ) :
    var σ (obs v S g) = var σ (obs v U g) := by
  have hn := Global.pin_norm hp
  rw [← centred_var hσ hn, ← centred_var hσ hn]
  apply sum_congr rfl
  intro x _
  rcases (hσ x).eq_or_lt with he|he
  · simp [centre, ← he]
  have hc : obs v S g x - ∑ z, σ z * obs v S g z =
      obs v U g x - ∑ z, σ z * obs v U g z := by
    have ht (A : Finset ι) : obs v A g x - ∑ z, σ z * obs v A g z =
        ∑ z, σ z * (obs v A g x - obs v A g z) := by
      simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, hn, one_mul]
    rw [ht, ht]
    refine sum_congr rfl fun y _ => ?_
    rcases (hσ y).eq_or_lt with hy|hy
    · simp [← hy]
    unfold obs
    rw [← sum_sub_distrib, ← sum_sub_distrib]
    refine congrArg (σ y * ·) (sum_subset hu ?_).symm
    intro j _ hj
    have heq : v j x = v j y := by
      simpa [outside, hj] using congrFun (Global.pin_fixed hp x y he hy) j
    rw [heq, sub_self]
  unfold centre
  rw [hc]
def momentConstant (K T : ℝ) : ℝ := 2 * Real.exp 2 * K^2 * T^2

omit [Fintype ι] [DecidableEq ι] in
lemma energy_nonneg (hp : ∀ x, 0 ≤ π x) (v : ι → Ω → X) (U : Finset ι) (h : ι → X → ℝ) :
    0 ≤ energy v U π h := sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      mul_nonneg (sum_nonneg fun x _ => hp x) (sq_nonneg _)

theorem charge_sum (hπ : ∀ x, 0 ≤ π x) (hσ : ∀ x, 0 ≤ σ x)
    (hs : Supported ν σ) (hn : ∑ x, ν x = 1)
    (hp : Global.Pin v π U σ) (hu : U ⊆ S)
    (hd : Dominated v S π K) (hsi : Spectral v U σ T)
    (hk : 1 ≤ K) (ht : 1 ≤ T)
    (hr : ∀ i ∈ U, ∀ a, marginal (v i) ν a ≤ Real.exp 2 * K * marginal (v i) σ a)
    (h : ι → X → ℝ) (t : ℝ) :
    (∑ i ∈ U, charge (obs v S h) t σ ν (v i)) ≤
      momentConstant K T * t^2 * energy v U π h / 4 := by
  let g := fun i => ratio σ ν (v i)
  let D := ∑ i ∈ U, kl (marginal (v i) ν) (marginal (v i) σ)
  let H := obs v S h
  let G := obs v U g
  have hτ := Global.pin_norm hp
  have hd0 : 0 ≤ D := sum_nonneg fun i _ =>
    kl_nonneg (hs.map (v i)) (by rw [marginal_sum, marginal_sum, hn, hτ])
  have hk0 : 0 ≤ K := by linarith
  have ht0 : 0 ≤ T := by linarith
  have hH : var σ H ≤ T * (K * energy v U π h) := by
    rw [show H = _ from rfl, var_free hp hσ hu]
    apply (var_le_energy hsi ht0 h).trans
    apply mul_le_mul_of_nonneg_left _ ht0
    unfold energy
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [mul_sum]
    refine sum_le_sum fun a _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (pin_ratio hπ hd hp hu i hi a) (sq_nonneg _)
  have hG : var σ G ≤ T * (2 * (Real.exp 2 * K) * D) := by
    apply (var_le_energy hsi ht0 g).trans
    apply mul_le_mul_of_nonneg_left _ ht0
    unfold D
    rw [mul_sum]
    exact sum_le_sum fun i hi => chi_bound (hs.map (v i))
      ((marginal_sum _ _).trans hn) ((marginal_sum _ _).trans hτ) hk (hr i hi)
  have hc : cov σ H G ^ 2 ≤ momentConstant K T * energy v U π h * D := by
    have hcs := sum_mul_sq_le_sq_mul_sq univ (centre σ H) (centre σ G)
    rw [centred_cov hσ hτ, centred_var hσ hτ, centred_var hσ hτ] at hcs
    refine (hcs.trans (mul_le_mul hH hG (var_nonneg hσ hτ _) ?_)).trans_eq ?_
    · exact (var_nonneg hσ hτ _).trans hH
    · unfold momentConstant
      ring
  have he : 0 ≤ momentConstant K T * energy v U π h :=
    mul_nonneg (by unfold momentConstant; positivity) (energy_nonneg hπ v U h)
  have ht' := square_bound (t := t) he hd0 hc
  unfold G at ht'
  rw [cov_sum] at ht'
  simp only [g, ratio_cov hs hn hτ] at ht'
  unfold charge
  rw [sum_sub_distrib, ← mul_sum]
  exact ht'.trans_eq (by ring)

end SpectralEntropy
