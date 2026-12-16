import SIBase

/-! # Clipping and large ratios: the last step of Proposition 8 -/
noncomputable section
namespace SpectralEntropy
open EntropyBridge

variable {Ω ι X : Type} [Fintype Ω] [Fintype ι] [Fintype X] [DecidableEq ι] [DecidableEq X]

private lemma clip_sum_div {J : Type} (s : Finset J) (f : J → ℝ) (d : ℝ) :
    (∑ j ∈ s, f j) / d = ∑ j ∈ s, f j / d := by
  simp only [div_eq_mul_inv, Finset.sum_mul]

/-! ### Entropy variational inequality -/

/-- Entropy variational inequality, from `kl_nonneg` against the normalised tilt of π. -/
theorem clip_variational {ρ π : Ω → ℝ} (hs : Supported ρ π) (hp : ∑ x, π x = 1)
    (hr : ∑ x, ρ x = 1) (φ : Ω → ℝ) :
    ∑ x, ρ x * φ x ≤ kl ρ π + Real.log (∑ x, π x * Real.exp (φ x)) := by
  obtain ⟨x0, hx0⟩ : ∃ x, 0 < π x := by
    by_contra hne
    push_neg at hne
    have h0 : ∑ x, π x = 0 :=
      Finset.sum_eq_zero fun x _ => le_antisymm (hne x) (hs.right x)
    rw [hp] at h0
    exact one_ne_zero h0
  have hZpos : 0 < ∑ x, π x * Real.exp (φ x) :=
    lt_of_lt_of_le (mul_pos hx0 (Real.exp_pos _))
      (Finset.single_le_sum (f := fun x => π x * Real.exp (φ x))
        (fun x _ => mul_nonneg (hs.right x) (Real.exp_pos _).le) (Finset.mem_univ x0))
  generalize hZdef : ∑ x, π x * Real.exp (φ x) = Z at hZpos ⊢
  have hσ : Supported ρ (fun x => π x * Real.exp (φ x) / Z) :=
    ⟨hs.left, fun x => div_nonneg (mul_nonneg (hs.right x) (Real.exp_pos _).le) hZpos.le,
      fun x hx => div_pos (mul_pos (hs.support x hx) (Real.exp_pos _)) hZpos⟩
  have hsum : ∑ x, ρ x = ∑ x, π x * Real.exp (φ x) / Z := by
    rw [hr, ← clip_sum_div, hZdef, div_self hZpos.ne']
  have hk := kl_nonneg hσ hsum
  have hterm : ∀ x, ρ x * Real.log (ρ x / (π x * Real.exp (φ x) / Z)) =
      ρ x * Real.log (ρ x / π x) - ρ x * φ x + ρ x * Real.log Z := by
    intro x
    rcases (hs.left x).eq_or_lt with h0 | h0
    · rw [← h0]; ring
    · have hπ := hs.support x h0
      rw [Real.log_div h0.ne' (div_pos (mul_pos hπ (Real.exp_pos _)) hZpos).ne',
        Real.log_div (mul_pos hπ (Real.exp_pos _)).ne' hZpos.ne',
        Real.log_mul hπ.ne' (Real.exp_pos _).ne', Real.log_exp,
        Real.log_div h0.ne' hπ.ne']
      ring
  have hkl : kl ρ (fun x => π x * Real.exp (φ x) / Z) =
      kl ρ π - ∑ x, ρ x * φ x + Real.log Z := by
    simp only [kl, hterm]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hr, one_mul]
  linarith

/-! ### Scalar inequalities for one symbol, with `p = π_i(z)` and `q = ρ_i(z)` -/

theorem clip_zero_of_supp {p q : ℝ} (hq : 0 ≤ q) (hs : 0 < q → 0 < p) (h0 : p = 0) :
    q = 0 := by
  rcases hq.eq_or_lt with h | h
  · exact h.symm
  · exfalso; linarith [hs h]

theorem clip_abs (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) : |min (q / p - 1) 1| ≤ 1 := by
  have h : 0 ≤ q / p := div_nonneg hq hp
  rw [abs_le]
  exact ⟨le_min (by linarith) (by norm_num), min_le_right _ _⟩

theorem clip_energy (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : 0 < q → 0 < p) :
    p * (min (q / p - 1) 1) ^ 2 ≤ (q - p) * min (q / p - 1) 1 := by
  rcases hp.eq_or_lt with h0 | h0
  · rw [← h0, clip_zero_of_supp hq hs h0.symm]; simp
  · have hp0 : p ≠ 0 := h0.ne'
    obtain ⟨r, hr0, rfl⟩ : ∃ r, 0 ≤ r ∧ q = p * r :=
      ⟨q / p, div_nonneg hq hp,
        by rw [mul_div_assoc', mul_comm p q, mul_div_assoc, div_self hp0, mul_one]⟩
    have hpr : p * r / p = r := by rw [mul_comm, mul_div_assoc, div_self hp0, mul_one]
    rw [hpr]
    rcases le_total (r - 1) 1 with hle | hle
    · rw [min_eq_left hle]; exact le_of_eq (by ring)
    · rw [min_eq_right hle]
      nlinarith [mul_nonneg h0.le (sub_nonneg.mpr hle)]

theorem clip_large (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : 0 < q → 0 < p) :
    p * (Real.exp (Real.log (max 1 (q / p / 2))) - 1) ≤
      (q - p) * min (q / p - 1) 1 / 2 := by
  rw [Real.exp_log (lt_of_lt_of_le one_pos (le_max_left 1 (q / p / 2)))]
  rcases hp.eq_or_lt with h0 | h0
  · rw [← h0, clip_zero_of_supp hq hs h0.symm]; simp
  · have hp0 : p ≠ 0 := h0.ne'
    obtain ⟨r, hr0, rfl⟩ : ∃ r, 0 ≤ r ∧ q = p * r :=
      ⟨q / p, div_nonneg hq hp,
        by rw [mul_div_assoc', mul_comm p q, mul_div_assoc, div_self hp0, mul_one]⟩
    have hpr : p * r / p = r := by rw [mul_comm, mul_div_assoc, div_self hp0, mul_one]
    rw [hpr]
    rcases le_total r 2 with hle | hle
    · rw [max_eq_left (show r / 2 ≤ 1 by linarith),
        min_eq_left (show r - 1 ≤ 1 by linarith)]
      nlinarith [mul_nonneg h0.le (sq_nonneg (r - 1))]
    · rw [max_eq_right (show (1 : ℝ) ≤ r / 2 by linarith),
        min_eq_right (show (1 : ℝ) ≤ r - 1 by linarith)]
      nlinarith

/-- `x log x - x + 1 ≤ (x-1) min(x-1,1) + x log max(1,x/2)`, scaled by `p`. -/
theorem clip_log (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : 0 < q → 0 < p) :
    q * Real.log (q / p) ≤
      (q - p) * min (q / p - 1) 1 + q * Real.log (max 1 (q / p / 2)) + (q - p) := by
  rcases hp.eq_or_lt with h0 | h0
  · rw [← h0, clip_zero_of_supp hq hs h0.symm]; simp
  · have hp0 : p ≠ 0 := h0.ne'
    obtain ⟨r, hr0, rfl⟩ : ∃ r, 0 ≤ r ∧ q = p * r :=
      ⟨q / p, div_nonneg hq hp,
        by rw [mul_div_assoc', mul_comm p q, mul_div_assoc, div_self hp0, mul_one]⟩
    have hpr : p * r / p = r := by rw [mul_comm, mul_div_assoc, div_self hp0, mul_one]
    rw [hpr]
    rcases le_total r 2 with hle | hle
    · rw [max_eq_left (show r / 2 ≤ 1 by linarith),
        min_eq_left (show r - 1 ≤ 1 by linarith), Real.log_one]
      have key : p * r * Real.log r ≤ p * r * (r - 1) := by
        rcases hr0.eq_or_lt with hz | hz
        · rw [← hz]; simp
        · exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hz)
            (mul_nonneg h0.le hz.le)
      linarith
    · have hr2 : 0 < r := by linarith
      rw [max_eq_right (show (1 : ℝ) ≤ r / 2 by linarith),
        min_eq_right (show (1 : ℝ) ≤ r - 1 by linarith),
        Real.log_div hr2.ne' two_ne_zero]
      have h1 : p * r * Real.log 2 ≤ p * r * (2 - 1) :=
        mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos two_pos) (mul_nonneg h0.le hr0)
      have h2 : p * 2 ≤ p * r := mul_le_mul_of_nonneg_left hle h0.le
      linarith

/-! ### Clipped tests and sums of observables -/

/-- The clipped marginal ratio `min (r_i - 1) 1`, with `0/0 = 0` off the support. -/
def clipH (v : ι → Ω → X) (ρ π : Ω → ℝ) (i : ι) (a : X) : ℝ :=
  min (marginal (v i) ρ a / marginal (v i) π a - 1) 1

/-- The large-ratio test `log max 1 (r_i / 2)`. -/
def clipG (v : ι → Ω → X) (ρ π : Ω → ℝ) (i : ι) (a : X) : ℝ :=
  Real.log (max 1 (marginal (v i) ρ a / marginal (v i) π a / 2))

/-- The gap `B = E_ρ H - E_π H` for the clipped test. -/
def clipGap (v : ι → Ω → X) (S : Finset ι) (ρ π : Ω → ℝ) : ℝ :=
  ∑ i ∈ S, ∑ a, (marginal (v i) ρ a - marginal (v i) π a) * clipH v ρ π i a

omit [Fintype ι] [DecidableEq ι] in
theorem clip_sum_obs (v : ι → Ω → X) (S : Finset ι) (h : ι → X → ℝ) (ρ : Ω → ℝ) :
    ∑ x, ρ x * obs v S h x = ∑ i ∈ S, ∑ a, marginal (v i) ρ a * h i a := by
  simp only [obs, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => (marginal_test (v i) ρ (h i)).symm

theorem clip_sum_centered {ρ : Ω → ℝ} (hr : ∑ x, ρ x = 1) (f : Ω → ℝ) (t E : ℝ) :
    ∑ x, ρ x * (t * (f x - E)) = t * (∑ x, ρ x * f x - E) := by
  have e : ∀ x, ρ x * (t * (f x - E)) = t * (ρ x * f x) - t * E * ρ x :=
    fun x => by ring
  rw [show (∑ x, ρ x * (t * (f x - E))) = ∑ x, (t * (ρ x * f x) - t * E * ρ x) from
      Finset.sum_congr rfl fun x _ => e x,
    Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hr]
  ring

/-! ### The final estimate -/

omit [Fintype ι] [DecidableEq ι] in
theorem clipping {v : ι → Ω → X} {S : Finset ι} {π ρ : Ω → ℝ} {c K : ℝ}
    (hs : Supported ρ π) (hp : ∑ x, π x = 1) (hr : ∑ x, ρ x = 1)
    (hc : 2 ≤ c) (hk : 1 ≤ K)
    (hM : BoundedMGF v S π c) (hU : UpperMGF v S π K) :
    (∑ i ∈ S, kl (marginal (v i) ρ) (marginal (v i) π)) ≤
       (1 + (1 + K/2) * c) * kl ρ π := by
  have hm : ∀ i, Supported (marginal (v i) ρ) (marginal (v i) π) := fun i => hs.map (v i)
  -- the clipped test is bounded and its energy is at most the gap
  have hHb : ∀ i ∈ S, ∀ a, |clipH v ρ π i a| ≤ 1 := fun i _ a =>
    clip_abs _ _ ((hm i).right a) ((hm i).left a)
  have hE : energy v S π (clipH v ρ π) ≤ clipGap v S ρ π := by
    unfold energy clipGap
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun a _ =>
      clip_energy _ _ ((hm i).right a) ((hm i).left a) ((hm i).support a)
  have hgap : ∑ x, ρ x * obs v S (clipH v ρ π) x - expect π (obs v S (clipH v ρ π)) =
      clipGap v S ρ π := by
    rw [clip_sum_obs, expect, clip_sum_obs]
    simp only [clipGap, sub_mul, Finset.sum_sub_distrib]
  -- clipping: B ≤ c D, taking t = 2/c
  have hB : clipGap v S ρ π ≤ c * kl ρ π := by
    have hc0 : 0 < c := by linarith
    have hcu : c * (2 / c) = 2 := by
      rw [mul_div_assoc', mul_comm, mul_div_assoc, div_self hc0.ne', mul_one]
    have ht0 : 0 ≤ 2 / c := div_nonneg (by norm_num) hc0.le
    have ht1 : 2 / c ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hc ht0
      linarith
    have hmgf : Real.log (∑ x, π x * Real.exp (2 / c * (obs v S (clipH v ρ π) x -
          expect π (obs v S (clipH v ρ π))))) ≤
        c * (2 / c) ^ 2 * energy v S π (clipH v ρ π) / 4 :=
      hM (clipH v ρ π) hHb (2 / c) ht0 ht1
    have hvar : ∑ x, ρ x * (2 / c * (obs v S (clipH v ρ π) x -
          expect π (obs v S (clipH v ρ π)))) ≤
        kl ρ π + Real.log (∑ x, π x * Real.exp (2 / c * (obs v S (clipH v ρ π) x -
          expect π (obs v S (clipH v ρ π))))) :=
      clip_variational hs hp hr _
    rw [clip_sum_centered hr, hgap] at hvar
    have hq : c * (2 / c) ^ 2 * energy v S π (clipH v ρ π) =
        2 * (2 / c) * energy v S π (clipH v ρ π) := by
      rw [show c * (2 / c) ^ 2 * energy v S π (clipH v ρ π) =
          c * (2 / c) * (2 / c) * energy v S π (clipH v ρ π) by ring, hcu]
    have h1 : 2 / c * energy v S π (clipH v ρ π) ≤ 2 / c * clipGap v S ρ π :=
      mul_le_mul_of_nonneg_left hE ht0
    have h3 : 2 / c * clipGap v S ρ π ≤ 2 * kl ρ π := by linarith
    have h4 := mul_le_mul_of_nonneg_left h3 hc0.le
    rw [← mul_assoc, hcu] at h4
    linarith
  -- large ratios: ∑ E_{ρ_i} G_i ≤ D + K B / 2
  have hGnn : ∀ i ∈ S, ∀ a, 0 ≤ clipG v ρ π i a := fun i _ a => by
    unfold clipG
    exact Real.log_nonneg (le_max_left _ _)
  have hUg : Real.log (∑ x, π x * Real.exp (obs v S (clipG v ρ π) x)) ≤
      K * ∑ i ∈ S, ∑ a, marginal (v i) π a * (Real.exp (clipG v ρ π i a) - 1) :=
    hU (clipG v ρ π) hGnn
  have hsumG : ∑ i ∈ S, ∑ a, marginal (v i) π a * (Real.exp (clipG v ρ π i a) - 1) ≤
      clipGap v S ρ π / 2 := by
    unfold clipGap
    rw [clip_sum_div]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [clip_sum_div]
    exact Finset.sum_le_sum fun a _ =>
      clip_large _ _ ((hm i).right a) ((hm i).left a) ((hm i).support a)
  have hvarG := clip_variational hs hp hr (obs v S (clipG v ρ π))
  rw [clip_sum_obs] at hvarG
  have hKX : K * ∑ i ∈ S, ∑ a, marginal (v i) π a * (Real.exp (clipG v ρ π i a) - 1) ≤
      K * (clipGap v S ρ π / 2) :=
    mul_le_mul_of_nonneg_left hsumG (by linarith)
  have hKB : (1 + K / 2) * clipGap v S ρ π ≤ (1 + K / 2) * (c * kl ρ π) :=
    mul_le_mul_of_nonneg_left hB (by linarith)
  -- pointwise comparison of the marginal entropies
  have hzero : ∀ i, ∑ a, (marginal (v i) ρ a - marginal (v i) π a) = 0 := fun i => by
    rw [Finset.sum_sub_distrib, marginal_sum, marginal_sum, hr, hp, sub_self]
  have hfin : ∑ i ∈ S, kl (marginal (v i) ρ) (marginal (v i) π) ≤
      clipGap v S ρ π + ∑ i ∈ S, ∑ a, marginal (v i) ρ a * clipG v ρ π i a := by
    calc ∑ i ∈ S, kl (marginal (v i) ρ) (marginal (v i) π)
        ≤ ∑ i ∈ S, ∑ a, ((marginal (v i) ρ a - marginal (v i) π a) * clipH v ρ π i a +
            marginal (v i) ρ a * clipG v ρ π i a +
            (marginal (v i) ρ a - marginal (v i) π a)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          unfold kl
          exact Finset.sum_le_sum fun a _ =>
            clip_log _ _ ((hm i).right a) ((hm i).left a) ((hm i).support a)
      _ = clipGap v S ρ π + ∑ i ∈ S, ∑ a, marginal (v i) ρ a * clipG v ρ π i a := by
          simp only [clipGap, Finset.sum_add_distrib, hzero, add_zero]
  linarith

end SpectralEntropy
