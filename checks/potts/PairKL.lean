import SmallTests

/-! # Two marginal entropies under one-sided joint domination
The key test is a sum of two squares in the square roots of the marginal
density ratios. It remains valid in the presence of hard exclusions. -/
noncomputable section

open EntropyBridge Finset

namespace Weak

theorem twoH_log_le {x : ℝ} (hx : 0 < x) : Real.log x ≤ x - 1 := by
  have := Real.add_one_le_exp (Real.log x)
  rw [Real.exp_log hx] at this
  linarith

theorem twoH_mul_ratio {p q : ℝ} (hp : 0 ≤ p) (hs : 0 < p → 0 < q) : q * (p / q) = p := by
  rcases eq_or_ne q 0 with hq | hq
  · have : p = 0 := le_antisymm (not_lt.mp fun h' => (hs h').ne' hq) hp
    simp [hq, this]
  · calc q * (p / q) = p * (q / q) := by ring
      _ = p := by rw [div_self hq, mul_one]

theorem twoH_sq_le {u : ℝ} (hu : 0 ≤ u) :
    (Real.sqrt u - 1) ^ 2 ≤ u * Real.log u - u + 1 := by
  obtain ⟨s, hs0, rfl⟩ : ∃ s, 0 ≤ s ∧ u = s ^ 2 :=
    ⟨Real.sqrt u, Real.sqrt_nonneg u, (Real.sq_sqrt hu).symm⟩
  rw [Real.sqrt_sq hs0, Real.log_pow]
  rcases hs0.eq_or_lt with h0 | hs
  · subst h0; norm_num
  · have h1 := twoH_log_le (inv_pos.mpr hs)
    rw [Real.log_inv] at h1
    have h2 : s * s⁻¹ = 1 := mul_inv_cancel₀ hs.ne'
    have h3 : s - 1 ≤ s * Real.log s := by
      nlinarith [mul_le_mul_of_nonneg_left h1 hs.le]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left h3 hs.le]

def twoH_R (u v : ℝ) : ℝ :=
  u * v - u - v + 1 + 2 * (Real.sqrt u - 1) ^ 2 + 2 * (Real.sqrt v - 1) ^ 2

theorem twoH_R_nonneg {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) : 0 ≤ twoH_R u v := by
  obtain ⟨p, hp0, rfl⟩ : ∃ p, 0 ≤ p ∧ u = p ^ 2 :=
    ⟨Real.sqrt u, Real.sqrt_nonneg u, (Real.sq_sqrt hu).symm⟩
  obtain ⟨q, hq0, rfl⟩ : ∃ q, 0 ≤ q ∧ v = q ^ 2 :=
    ⟨Real.sqrt v, Real.sqrt_nonneg v, (Real.sq_sqrt hv).symm⟩
  unfold twoH_R
  rw [Real.sqrt_sq hp0, Real.sqrt_sq hq0]
  nlinarith [sq_nonneg (p * q - 1), sq_nonneg (p + q - 2)]

theorem twoH_step1 {r m u v : ℝ} (hr : 0 ≤ r) (hm : 0 ≤ m) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hpos : 0 < r → 0 < m ∧ 0 < u ∧ 0 < v) :
    r * Real.log u + r * Real.log v ≤ r * Real.log (r / m) + m * (u * v) - r := by
  rcases hr.eq_or_lt with h0 | hr'
  · subst h0
    linarith [mul_nonneg hm (mul_nonneg hu hv)]
  · obtain ⟨hm', hu', hv'⟩ := hpos hr'
    have huv : 0 < m * (u * v) := mul_pos hm' (mul_pos hu' hv')
    have hl := twoH_log_le (div_pos huv hr')
    rw [Real.log_div huv.ne' hr'.ne', Real.log_mul hm'.ne' (mul_pos hu' hv').ne',
      Real.log_mul hu'.ne' hv'.ne'] at hl
    have hc := twoH_mul_ratio huv.le (fun _ => hr')
    rw [Real.log_div hr'.ne' hm'.ne']
    nlinarith [mul_le_mul_of_nonneg_left hl hr'.le]

theorem twoH_hell {I : Type*} [Fintype I] {p q : I → ℝ} (h : Supported p q)
    (hs : ∑ i, p i = ∑ i, q i) :
    ∑ i, q i * (Real.sqrt (p i / q i) - 1) ^ 2 ≤ kl p q := by
  have key : ∀ i, q i * (Real.sqrt (p i / q i) - 1) ^ 2 ≤
      p i * Real.log (p i / q i) - p i + q i := by
    intro i
    have hm := twoH_mul_ratio (h.left i) (h.support i)
    calc q i * (Real.sqrt (p i / q i) - 1) ^ 2
        ≤ q i * (p i / q i * Real.log (p i / q i) - p i / q i + 1) :=
          mul_le_mul_of_nonneg_left (twoH_sq_le (div_nonneg (h.left i) (h.right i))) (h.right i)
      _ = p i * Real.log (p i / q i) - p i + q i := by
          linear_combination (Real.log (p i / q i) - 1) * hm
  calc ∑ i, q i * (Real.sqrt (p i / q i) - 1) ^ 2
      ≤ ∑ i, (p i * Real.log (p i / q i) - p i + q i) := Finset.sum_le_sum fun i _ => key i
    _ = kl p q := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hs]
        simp only [kl]
        ring

theorem twoH_inner {J : Type*} [Fintype J] {B v : J → ℝ} (hB : ∑ j, B j = 1)
    (hBv : ∑ j, B j * v j = 1) (c : ℝ) :
    ∑ j, B j * twoH_R c (v j) =
      2 * (Real.sqrt c - 1) ^ 2 + 2 * ∑ j, B j * (Real.sqrt (v j) - 1) ^ 2 := by
  have e : ∀ j, B j * twoH_R c (v j) = c * (B j * v j) - c * B j - B j * v j + B j
      + 2 * (Real.sqrt c - 1) ^ 2 * B j + 2 * (B j * (Real.sqrt (v j) - 1) ^ 2) := fun j => by
    unfold twoH_R; ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  linear_combination (c - 1) * hBv + (1 - c + 2 * (Real.sqrt c - 1) ^ 2) * hB

theorem twoH_double {I J : Type*} [Fintype I] [Fintype J] {A u : I → ℝ} {B v : J → ℝ}
    (hA : ∑ i, A i = 1) (hB : ∑ j, B j = 1) (hBv : ∑ j, B j * v j = 1) :
    ∑ i, A i * ∑ j, B j * twoH_R (u i) (v j) =
      2 * ∑ i, A i * (Real.sqrt (u i) - 1) ^ 2 + 2 * ∑ j, B j * (Real.sqrt (v j) - 1) ^ 2 := by
  have e : ∀ i, A i * (2 * (Real.sqrt (u i) - 1) ^ 2 +
      2 * ∑ j, B j * (Real.sqrt (v j) - 1) ^ 2) =
      2 * (A i * (Real.sqrt (u i) - 1) ^ 2) +
        2 * (∑ j, B j * (Real.sqrt (v j) - 1) ^ 2) * A i := fun i => by ring
  simp only [twoH_inner hB hBv, e, Finset.sum_add_distrib, ← Finset.mul_sum]
  linear_combination 2 * (∑ j, B j * (Real.sqrt (v j) - 1) ^ 2) * hA

def twoH_rt {Ω I : Type*} [Fintype Ω] [Fintype I] [DecidableEq I]
    (f : Ω → I) (ρ π : Ω → ℝ) (i : I) : ℝ :=
  marginal f ρ i / marginal f π i

theorem twoH_le_marginal {Ω I : Type*} [Fintype Ω] [Fintype I] [DecidableEq I]
    {ρ : Ω → ℝ} (f : Ω → I) (h : ∀ x, 0 ≤ ρ x) (x : Ω) : ρ x ≤ marginal f ρ (f x) :=
  Finset.single_le_sum (fun y _ => h y) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)

theorem twoH_rt_pos {Ω I : Type*} [Fintype Ω] [Fintype I] [DecidableEq I]
    {ρ π : Ω → ℝ} (h : Supported ρ π) (f : Ω → I) {x : Ω} (hx : 0 < ρ x) :
    0 < twoH_rt f ρ π (f x) := by
  show 0 < marginal f ρ (f x) / marginal f π (f x)
  exact div_pos (hx.trans_le (twoH_le_marginal f h.left x))
    ((h.support x hx).trans_le (twoH_le_marginal f h.right x))

theorem twoH_rt_nonneg {Ω I : Type*} [Fintype Ω] [Fintype I] [DecidableEq I]
    {ρ π : Ω → ℝ} (h : Supported ρ π) (f : Ω → I) (i : I) : 0 ≤ twoH_rt f ρ π i := by
  show 0 ≤ marginal f ρ i / marginal f π i
  exact div_nonneg ((h.map f).left i) ((h.map f).right i)

theorem twoH_mass {Ω I : Type*} [Fintype Ω] [Fintype I] [DecidableEq I]
    {ρ π : Ω → ℝ} (h : Supported ρ π) (f : Ω → I) :
    ∑ x, π x * twoH_rt f ρ π (f x) = ∑ x, ρ x := by
  rw [← marginal_test f π (twoH_rt f ρ π), ← marginal_sum f ρ]
  exact Finset.sum_congr rfl fun i _ =>
    twoH_mul_ratio ((h.map f).left i) ((h.map f).support i)

theorem two {Ω I J : Type} [Fintype Ω] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {ρ π : Ω → ℝ} (h : Supported ρ π) (hr : ∑ x, ρ x = 1) (hp : ∑ x, π x = 1)
    (f : Ω → I) (g : Ω → J) {t : ℝ} (ht : 0 ≤ t)
    (dom : ∀ F : I → J → ℝ, (∀ i j, 0 ≤ F i j) →
      ∑ x, π x * F (f x) (g x) ≤ (1+t) *
        ∑ i, marginal f π i * ∑ j, marginal g π j * F i j) :
    kl (marginal f ρ) (marginal f π) + kl (marginal g ρ) (marginal g π)
      ≤ (1+4*t) * kl ρ π := by
  have hf := h.map f
  have hg := h.map g
  have hAf : ∑ i, marginal f π i = 1 := (marginal_sum f π).trans hp
  have hAg : ∑ j, marginal g π j = 1 := (marginal_sum g π).trans hp
  have hsf : ∑ i, marginal f ρ i = ∑ i, marginal f π i :=
    (marginal_sum f ρ).trans (hr.trans hAf.symm)
  have hsg : ∑ j, marginal g ρ j = ∑ j, marginal g π j :=
    (marginal_sum g ρ).trans (hr.trans hAg.symm)
  have hvg : ∑ j, marginal g π j * twoH_rt g ρ π j = 1 :=
    (marginal_test g π (twoH_rt g ρ π)).trans ((twoH_mass h g).trans hr)
  -- Step 1: Gibbs inequality against the product of the two marginal densities.
  have hS1 : kl (marginal f ρ) (marginal f π) + kl (marginal g ρ) (marginal g π) ≤
      kl ρ π + ∑ x, π x * (twoH_rt f ρ π (f x) * twoH_rt g ρ π (g x)) - 1 := by
    have hkf : kl (marginal f ρ) (marginal f π) =
        ∑ x, ρ x * Real.log (twoH_rt f ρ π (f x)) :=
      marginal_test f ρ (fun i => Real.log (twoH_rt f ρ π i))
    have hkg : kl (marginal g ρ) (marginal g π) =
        ∑ x, ρ x * Real.log (twoH_rt g ρ π (g x)) :=
      marginal_test g ρ (fun j => Real.log (twoH_rt g ρ π j))
    have hkD : kl ρ π = ∑ x, ρ x * Real.log (ρ x / π x) := rfl
    have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) =>
      twoH_step1 (h.left x) (h.right x) (twoH_rt_nonneg h f (f x)) (twoH_rt_nonneg h g (g x))
        (fun hx => ⟨h.support x hx, twoH_rt_pos h f hx, twoH_rt_pos h g hx⟩)
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hsum
    linarith
  -- Step 2: apply the domination hypothesis to the nonnegative remainder.
  have hS2 : ∑ x, π x * (twoH_rt f ρ π (f x) * twoH_rt g ρ π (g x)) - 1 ≤
      2 * t * (∑ i, marginal f π i * (Real.sqrt (twoH_rt f ρ π i) - 1) ^ 2 +
        ∑ j, marginal g π j * (Real.sqrt (twoH_rt g ρ π j) - 1) ^ 2) := by
    have hd : ∑ x, π x * twoH_R (twoH_rt f ρ π (f x)) (twoH_rt g ρ π (g x)) ≤ (1 + t) *
        ∑ i, marginal f π i * ∑ j, marginal g π j *
          twoH_R (twoH_rt f ρ π i) (twoH_rt g ρ π j) :=
      dom (fun i j => twoH_R (twoH_rt f ρ π i) (twoH_rt g ρ π j))
        (fun i j => twoH_R_nonneg (twoH_rt_nonneg h f i) (twoH_rt_nonneg h g j))
    rw [twoH_double hAf hAg hvg] at hd
    have e : ∀ x, π x * twoH_R (twoH_rt f ρ π (f x)) (twoH_rt g ρ π (g x)) =
        π x * (twoH_rt f ρ π (f x) * twoH_rt g ρ π (g x)) - π x * twoH_rt f ρ π (f x)
          - π x * twoH_rt g ρ π (g x) + π x
          + 2 * (π x * (Real.sqrt (twoH_rt f ρ π (f x)) - 1) ^ 2)
          + 2 * (π x * (Real.sqrt (twoH_rt g ρ π (g x)) - 1) ^ 2) := fun x => by
      unfold twoH_R; ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hd
    have hPx : ∑ x, π x * (Real.sqrt (twoH_rt f ρ π (f x)) - 1) ^ 2 =
        ∑ i, marginal f π i * (Real.sqrt (twoH_rt f ρ π i) - 1) ^ 2 :=
      (marginal_test f π (fun i => (Real.sqrt (twoH_rt f ρ π i) - 1) ^ 2)).symm
    have hQx : ∑ x, π x * (Real.sqrt (twoH_rt g ρ π (g x)) - 1) ^ 2 =
        ∑ j, marginal g π j * (Real.sqrt (twoH_rt g ρ π j) - 1) ^ 2 :=
      (marginal_test g π (fun j => (Real.sqrt (twoH_rt g ρ π j) - 1) ^ 2)).symm
    have hmf := twoH_mass h f
    have hmg := twoH_mass h g
    linarith
  -- Step 3: Hellinger terms are bounded by the marginal entropies.
  have hMf := kl_marginal_le h f
  have hMg := kl_marginal_le h g
  have hPf : ∑ i, marginal f π i * (Real.sqrt (twoH_rt f ρ π i) - 1) ^ 2 ≤
      kl (marginal f ρ) (marginal f π) := twoH_hell hf hsf
  have hPg : ∑ j, marginal g π j * (Real.sqrt (twoH_rt g ρ π j) - 1) ^ 2 ≤
      kl (marginal g ρ) (marginal g π) := twoH_hell hg hsg
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add hPf hPg) ht,
    mul_le_mul_of_nonneg_left (add_le_add hMf hMg) ht]

end Weak

end
