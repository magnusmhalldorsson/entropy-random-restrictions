import PottsConditional
/-! # Expected product of agreement factors
Averaging a single update at a time avoids independence assumptions
on the neighbouring colours. -/
open Finset EntropyBridge SpectralEntropy
open scoped Classical
noncomputable section
namespace WeightedPotts.Model
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {q : ℕ} {δ S η : ℝ} (M : Model G q δ S η)

def safety (δ η : ℝ) := Real.exp (-(1 / (η * κ δ)))

lemma loss_sum (i : V) (B : Finset V) : (∑ j ∈ B, M.loss i j) ≤ S / κ δ := by
  have hk := M.data.rate
  have hδ : κ δ ≤ δ := by
    refine (min_le_right _ _).trans ?_
    rw [div_le_iff₀ (by linarith [M.delta] : 0 < 1 + δ)]
    nlinarith [sq_nonneg δ]
  have hd : ∑ j, M.loss i j = degree G M.β i := (degree_eq _ _ _).symm
  have h : (∑ j ∈ B, M.loss i j) ≤ degree G M.β i := by
    rw [← hd]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => (M.loss_bounds i j).1
  apply h.trans
  rw [le_div_iff₀ hk, mul_comm]
  have hpos : 0 ≤ degree G M.β i := hd ▸ sum_nonneg fun j _ => (M.loss_bounds i j).1
  exact (mul_le_mul_of_nonneg_right hδ hpos).trans (M.relative i)

lemma factor_lower (i j) :
    Real.exp (-(M.loss i j / max 1 S / η)) ≤ 1 - M.loss i j / max 1 S := by
  have hη := M.eta
  let u := M.loss i j / max 1 S
  have hp : 0 < max 1 S := lt_of_lt_of_le one_pos (le_max_left _ _)
  have h0 : 0 ≤ u := div_nonneg (M.loss_bounds i j).1 hp.le
  have h1 : u ≤ 1-η := (div_le_iff₀ hp).mpr (M.loss_bounds i j).2
  have h2 : 0 < 1-u := by linarith
  change Real.exp (-(u / η)) ≤ 1 - u
  rw [← Real.le_log_iff_exp_le h2]
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr h2)
  rw [Real.log_inv, inv_eq_one_div] at h
  have hl : 1 / (1-u) - 1 ≤ u / η := by
    rw [sub_le_iff_le_add, div_le_iff₀ h2]
    field_simp
    nlinarith
  linarith

lemma product_lower (i) (B : Finset V) :
    safety δ η ≤ ∏ j ∈ B, (1 - M.loss i j / max 1 S) := by
  refine le_trans ?_ (prod_le_prod (fun j _ => (Real.exp_pos _).le)
      (fun j _ => M.factor_lower i j))
  rw [← Real.exp_sum, safety, Real.exp_le_exp, sum_neg_distrib,
      ← Finset.sum_div, ← Finset.sum_div, neg_le_neg_iff]
  have hk := M.data.rate
  have hη := M.eta
  have hm : 0 < max 1 S := lt_of_lt_of_le one_pos (le_max_left _ _)
  have h := (le_div_iff₀ hk).mp (M.loss_sum i B)
  field_simp
  exact h.trans (le_max_right _ _)

variable {M} {U : Finset V} {π : M.State → ℝ}

lemma product_average (hp : Global.Pin M.site M.law U π) (i : V) (a : Fin q)
    (B : Finset V) (hb : B ⊆ U) :
    (∏ j ∈ B, (1 - M.loss i j / max 1 S)) ≤
      ∑ x, π x * ∏ j ∈ B, M.agreeFactor i j a.val x.val := by
  have hn := Global.pin_nonneg (fun y => (M.law_pos y).le) hp
  induction B using Finset.induction_on with
  | empty => simp only [prod_empty,mul_one,Global.pin_norm hp,le_refl]
  | @insert j B hj ih =>
    obtain ⟨hjU,hB⟩ := insert_subset_iff.mp hb
    let R := fun x : M.State => ∏ k ∈ B, M.agreeFactor i k a.val x.val
    have hR (x : M.State) : 0 ≤ R x :=
      prod_nonneg fun k _ => (M.factor_bounds _ _ _ _).1
    have he (x y : M.State) (heq : outside M.site {j} x = outside M.site {j} y) : R x = R y := by
      apply prod_congr rfl
      intro k hk
      have hkj : k ≠ j := ne_of_mem_of_not_mem hk hj
      have he' := (M.agree _ _ _).mp heq k (by simpa)
      simp only [agreeFactor, he']
    have hc := resample hp hjU a R he
    have hu : (∑ x, π x * (if M.site j x = a then R x else 0)) ≤
        (1 / max 1 S) * ∑ x, π x * R x := by
      rw [hc,mul_sum]
      apply sum_le_sum
      intro x _
      rw [mul_left_comm (1 / max 1 S)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (M.kernel_cap _ _ _) (hR x)) (hn x)
    have hf (x : M.State) :
        π x * (M.agreeFactor i j a.val x.val * R x) =
        π x * R x - M.loss i j * (π x * (if M.site j x = a then R x else 0)) := by
      have hh : M.site j x = a ↔ x.val j = a.val := Fin.ext_iff
      by_cases h : x.val j = a.val <;> by_cases he : G.Adj i j <;>
        simp [agreeFactor, loss, hh, h, he]; ring
    rw [prod_insert hj]
    simp_rw [prod_insert hj]
    change _ ≤ ∑ x, π x * (M.agreeFactor i j a.val x.val * R x)
    simp_rw [hf, sum_sub_distrib, ← mul_sum]
    have ht := mul_le_mul_of_nonneg_left hu (M.loss_bounds i j).1
    have ht' := mul_le_mul_of_nonneg_left (ih hB)
      ((Real.exp_pos _).le.trans (M.factor_lower i j))
    change _ ≤ (1 - M.loss i j / max 1 S) * ∑ x, π x * R x at ht'
    refine ht'.trans ?_
    rw [sub_mul, one_mul, div_eq_mul_one_div, mul_assoc]
    exact sub_le_sub_left ht _

lemma marginal_kernel (hp : Global.Pin M.site M.law U π) {i} (hi : i ∈ U) (a : Fin q) :
    marginal (M.site i) π a = ∑ x, π x * M.kernel i x.val a.val := by
  have h := resample hp hi a (fun _ => 1) (by intros; rfl)
  simpa only [marginal, sum_filter, mul_ite, mul_one, mul_zero] using h

/-- Compare an arbitrary feasible exterior with the entire pinned law. -/
lemma compare_average (hp : Global.Pin M.site M.law U π) (i : V) (a : Fin q)
    (z : M.State) (hz : ∀ x, 0 < π x → ∀ j ∉ U, x.val j = z.val j) :
    κ δ * safety δ η * M.kernel i z.val a.val ≤ ∑ x, π x * M.kernel i x.val a.val := by
  let c := κ δ * M.kernel i z.val a.val
  have hc : 0 ≤ c := mul_nonneg M.data.rate.le (M.kernel_nonneg _ _ _)
  have hh := (M.product_lower i U).trans (product_average hp i a U (Subset.refl _))
  rw [mul_right_comm]
  refine (mul_le_mul_of_nonneg_left hh hc).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [mul_left_comm]
  rcases (Global.pin_nonneg (fun y => (M.law_pos y).le) hp x).eq_or_lt with he|he
  · rw [← he, zero_mul, zero_mul]
  exact mul_le_mul_of_nonneg_left (M.kernel_compare i a.val x.val z.val U (hz x he)) he.le

def amplification (δ η : ℝ) := 1 / (κ δ * safety δ η)

theorem dominated (M : Model G q δ S η) (U : Finset V) (π : M.State → ℝ)
    (hp : Global.Pin M.site M.law U π) :
    Dominated M.site U π (amplification δ η) := by
  intro i hi a y
  have hn := Global.pin_nonneg (fun z => (M.law_pos z).le) hp
  have hk := M.data.rate
  have hb : 0 < safety δ η := Real.exp_pos _
  have h0 : 0 ≤ marginal (M.site i) π a := sum_nonneg fun x _ => hn x
  by_cases hy : 0 < marginal (outside M.site {i}) π y
  · obtain ⟨z,hz,he⟩ : ∃ z, 0 < π z ∧ outside M.site {i} z = y := by
      by_contra! h
      exact (not_le.mpr hy) (sum_nonpos fun z hz =>
        not_lt.mp fun hz' => h z hz' (mem_filter.mp hz).2)
    subst y
    rw [heat_bath hp hi z hz a, amplification, one_div, le_inv_mul_iff₀ (mul_pos hk hb),
      marginal_kernel hp hi a]
    apply compare_average hp
    intro x hx j hj
    exact (M.agree U x z).mp (Global.pin_fixed hp x z hx hz) j (mem_compl.mpr hj)
  · have h : marginal (outside M.site {i}) π y = 0 :=
      le_antisymm (not_lt.mp hy) (sum_nonneg fun x _ => hn x)
    rw [marginal_given, h, div_zero]
    exact mul_nonneg (div_nonneg zero_le_one (mul_pos hk hb).le) h0

end WeightedPotts.Model
