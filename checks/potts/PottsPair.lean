import PottsInfluence
/-! # Pair dependence via the joint law before and after a heat-bath step -/
open Finset EntropyBridge SpectralEntropy
open scoped Classical
noncomputable section
namespace WeightedPotts.Model
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {q : ℕ} {δ S η : ℝ} (M : Model G q δ S η)

open SmallTests
def joint (π : M.State → ℝ) (i : V) (a b : Fin q) :=
  ∑ x with M.site i x = a, π x * M.kernel i x.val b.val

variable {M} {π : M.State → ℝ} {U : Finset V} {i : V}

lemma joint_left (M : Model G q δ S η) (π : M.State → ℝ) (i : V) (a : Fin q) :
    ∑ b, M.joint π i a b = marginal (M.site i) π a := by
  unfold joint
  rw [sum_comm]
  simp only [← mul_sum, M.kernel_sum, mul_one, marginal]

lemma joint_right (hp : Global.Pin M.site M.law U π) (hi : i ∈ U) (b : Fin q) :
    ∑ a, M.joint π i a b = marginal (M.site i) π b := by
  unfold joint
  rw [sum_fiberwise, marginal_kernel hp hi b]

lemma joint_minorant (hp : Global.Pin M.site M.law U π) (hi : i ∈ U) (a b : Fin q) :
    κ δ * safety δ η * marginal (M.site i) π a * marginal (M.site i) π b ≤
    M.joint π i a b := by
  have hm := fun x => (M.law_pos x).le
  have hn := Global.pin_nonneg hm hp
  let p := marginal (M.site i) π a
  have hp0 : 0 ≤ p := sum_nonneg fun x _ => hn x
  rcases hp0.eq_or_lt with he|he
  · change _ * p * _ ≤ _
    rw [← he,mul_zero,zero_mul]
    exact sum_nonneg fun x _ => mul_nonneg (hn x) (M.kernel_nonneg _ _ _)
  let τ := given (M.site i) π a
  have ht := SmallTests.pin_more hm hp i he
  have htn := Global.pin_nonneg hm ht
  have hj : p * (∑ x, τ x * M.kernel i x.val b.val) = M.joint π i a b :=
    Reveal.fibre_average hn (fun x => M.kernel i x.val b.val) (M.site i) a
  have hpoint (y : M.State) (hy : 0 < π y) :
      κ δ * safety δ η * M.kernel i y.val b.val ≤ ∑ x, τ x * M.kernel i x.val b.val := by
    have hu := product_average ht i b (U.erase i) (Subset.refl _)
    have hh := (M.product_lower i (U.erase i)).trans hu
    rw [mul_right_comm]
    refine (mul_le_mul_of_nonneg_left hh
      (mul_nonneg M.data.rate.le (M.kernel_nonneg i y.val b.val))).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [mul_left_comm]
    rcases (htn x).eq_or_lt with hx|hx
    · have hhx : 0 = τ x := hx; rw [← hx, ← hhx, zero_mul, zero_mul]
    · have hx' : 0 < π x := by
        by_contra! h
        have hhx := le_antisymm h (hn x)
        simp [given,hhx] at hx
      have hag : ∀ j ∉ U, x.val j = y.val j := fun j hj =>
        (M.agree U x y).mp (Global.pin_fixed hp x y hx' hy) j (mem_compl.mpr hj)
      have hcmp := M.kernel_compare i b.val x.val y.val U hag
      rw [← prod_erase_mul U (fun j => M.agreeFactor i j b.val x.val) hi,
          show M.agreeFactor i i b.val x.val = 1 by simp [agreeFactor], mul_one] at hcmp
      exact mul_le_mul_of_nonneg_left hcmp hx.le
  have hbound : κ δ * safety δ η * marginal (M.site i) π b ≤ ∑ x, τ x * M.kernel i x.val b.val := by
    rw [marginal_kernel hp hi b, mul_sum]
    calc
      _ ≤ ∑ y, π y * (∑ x, τ x * M.kernel i x.val b.val) := by
        apply sum_le_sum
        intro y _
        rw [mul_left_comm]
        rcases (hn y).eq_or_lt with hz|hz
        · rw [← hz,zero_mul,zero_mul]
        exact mul_le_mul_of_nonneg_left (hpoint y hz) hz.le
      _ = _ := by rw [← sum_mul,Global.pin_norm hp,one_mul]
  rw [← hj, mul_comm (κ δ * safety δ η), mul_assoc]
  exact mul_le_mul_of_nonneg_left hbound hp0

/-- A joint law with identical marginals and a product component of mass c
has covariance at most (1-c) times the marginal variance. -/
lemma minor_cov {X : Type} [Fintype X] (p : X → ℝ) (J : X → X → ℝ) (c : ℝ)
    (hn : ∑ a, p a = 1) (hl : ∀ a, ∑ b, J a b = p a) (hr : ∀ b, ∑ a, J a b = p b)
    (hm : ∀ a b, c * p a * p b ≤ J a b) (f : X → ℝ) :
    (∑ a, ∑ b, J a b * (f a * f b)) - (∑ a, p a * f a)^2 ≤ (1-c)*var p f := by
  have hs : (∑ a, ∑ b, (J a b * (f a * f b) - c * (p a * f a) * (p b * f b))) ≤
      ∑ a, ∑ b, ((J a b - c * p a * p b) * (f a)^2 / 2 +
                  (J a b - c * p a * p b) * (f b)^2 / 2) := by
    refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
    linarith only [mul_nonneg (sub_nonneg.mpr (hm a b)) (sq_nonneg (f a - f b))]
  have he : (∑ a, ∑ b, c * (p a * f a) * (p b * f b)) = c * (∑ a, p a * f a)^2 := by
    simp only [← mul_sum, ← sum_mul]
    ring
  have h1 : (∑ a, ∑ b, (J a b - c * p a * p b) * (f a)^2 / 2) =
      (1-c) * (∑ a, p a * f a ^ 2) / 2 := by
    simp only [← Finset.sum_div, ← sum_mul, sum_sub_distrib, hl, ← mul_sum, hn, mul_one]
    simp only [sub_mul, sum_sub_distrib, mul_assoc, ← mul_sum]
    ring
  have h2 : (∑ a, ∑ b, (J a b - c * p a * p b) * (f b)^2 / 2) =
      (1-c) * (∑ a, p a * f a ^ 2) / 2 := by
    rw [sum_comm]
    simp only [← Finset.sum_div, ← sum_mul, sum_sub_distrib, hr, ← mul_sum, hn, mul_one]
    simp only [sub_mul, sum_sub_distrib, mul_assoc, ← mul_sum]
    ring
  simp only [sum_sub_distrib, sum_add_distrib, he] at hs
  unfold var
  linarith only [hs,h1,h2]

variable (M)
def predicted (i : V) (f : Fin q → ℝ) (x : M.State) :=
  ∑ a : Fin q, M.kernel i x.val a.val * f a

variable {M}
lemma predict_test (hp : Global.Pin M.site M.law U π) (hi : i ∈ U) (f : Fin q → ℝ)
    (R : M.State → ℝ) (hR : ∀ x y, outside M.site {i} x = outside M.site {i} y → R x = R y) :
    (∑ x, π x * (f (M.site i x) * R x)) = ∑ x, π x * (M.predicted i f x * R x) := by
  unfold predicted
  simp only [sum_mul, mul_sum]
  conv_rhs => rw [sum_comm]
  have he (a : Fin q) :
      (∑ x, π x * (M.kernel i x.val a.val * f a * R x)) =
      ∑ x, π x * (if M.site i x = a then f a * R x else 0) := by
    simp only [mul_assoc]
    exact (resample hp hi a (fun x => f a * R x) (fun x y he => by rw [hR x y he])).symm
  simp_rw [he]
  rw [sum_comm]
  simp only [← mul_sum, sum_ite_eq, mem_univ, if_true]

lemma predict_mean (hp : Global.Pin M.site M.law U π) (hi : i ∈ U) (f : Fin q → ℝ) :
    (∑ x, π x * M.predicted i f x) = ∑ a, marginal (M.site i) π a * f a := by
  rw [marginal_test]
  simpa only [mul_one] using (predict_test hp hi f (fun _ => 1) (by intros; rfl)).symm

lemma predict_exterior (M : Model G q δ S η) (i f) (x y : M.State)
    (he : outside M.site {i} x = outside M.site {i} y) : M.predicted i f x = M.predicted i f y := by
  have hh : ∀ j, j ≠ i → x.val j = y.val j := fun j hj =>
    (M.agree _ _ _).mp he j (by simpa)
  simp only [predicted,kernel,denom,M.score_eq i _ _ hh]

lemma predict_var (hp : Global.Pin M.site M.law U π) (hi : i ∈ U) (f : Fin q → ℝ) :
    var π (M.predicted i f) ≤ (1 - κ δ * safety δ η) * var π (f ∘ M.site i) := by
  have hn : ∑ a, marginal (M.site i) π a = 1 := (marginal_sum _ _).trans (Global.pin_norm hp)
  have h1 : (∑ a, ∑ b, M.joint π i a b * (f a * f b)) =
      ∑ x, π x * (M.predicted i f x)^2 := by
    have h := predict_test hp hi f _ (M.predict_exterior i f)
    simp only [← sq] at h
    rw [← h, ← sum_fiberwise univ (M.site i) (fun x => π x * (f (M.site i x) * M.predicted i f x))]
    apply sum_congr rfl
    intro a _
    unfold joint predicted
    simp only [sum_mul, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun x hx => sum_congr rfl fun b _ => ?_
    rw [(mem_filter.mp hx).2]
    ring
  have h := minor_cov _ _ _ hn (M.joint_left π i) (joint_right hp hi) (joint_minorant hp hi) f
  unfold var at *
  rw [h1, marginal_test (M.site i) π (fun a => f a ^ 2)] at h
  simp only [Function.comp_apply]
  rw [predict_mean hp hi f, ← marginal_test (M.site i) π f]
  exact h

lemma pair_cov (hp : Global.Pin M.site M.law U π) (hi : i ∈ U)
    {j : V} (hij : i ≠ j) (f g : Fin q → ℝ) :
    cov π (f ∘ M.site i) (g ∘ M.site j) = cov π (M.predicted i f) (g ∘ M.site j) := by
  have hR (x y : M.State) (he : outside M.site {i} x = outside M.site {i} y) :
      (g ∘ M.site j) x = (g ∘ M.site j) y := by
    have h : M.site j x = M.site j y := by simpa [outside,hij.symm] using congrFun he j
    exact congrArg g h
  unfold cov
  rw [predict_mean hp hi f, marginal_test, ← predict_test hp hi f _ hR]
  rfl

def pairRate (δ η : ℝ) := Real.sqrt (1 - κ δ * safety δ η)

lemma pairRate_lt (hd : 0 < δ) (he : 0 < η) : pairRate δ η < 1 := by
  unfold pairRate
  have h := positive_minorant hd he
  nlinarith [Real.sq_sqrt (sub_nonneg.mpr h.2), h.1]

theorem pair_bound (hp : Global.Pin M.site M.law U π) (hi : i ∈ U)
    {j : V} (hij : i ≠ j) :
    MaxCorr π (M.site i) (M.site j) (pairRate δ η) := by
  intro f g hf hg
  have hn := Global.pin_norm hp
  have h0 := Global.pin_nonneg (fun z => (M.law_pos z).le) hp
  rw [pair_cov hp hi hij]
  have hc := sum_mul_sq_le_sq_mul_sq univ (centre π (M.predicted i f)) (centre π (g ∘ M.site j))
  rw [centred_cov h0 hn, centred_var h0 hn, centred_var h0 hn] at hc
  have h := hc.trans (mul_le_mul_of_nonneg_right (predict_var hp hi f) hg.le)
  rw [div_le_iff₀ (mul_pos (Real.sqrt_pos.mpr hf) (Real.sqrt_pos.mpr hg))]
  unfold pairRate
  rw [← Real.sqrt_mul hf.le, ← Real.sqrt_mul (sub_nonneg.mpr
    (positive_minorant M.delta M.eta).2), ← mul_assoc]
  exact (Real.le_sqrt (abs_nonneg _) ((sq_nonneg _).trans h)).mpr (by rwa [sq_abs])
end WeightedPotts.Model
