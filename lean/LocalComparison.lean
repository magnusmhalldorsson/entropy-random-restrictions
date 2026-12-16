import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Scalar comparison from Section 3 of Random-Restrictions.
The scalar entropy cost is used on supported inputs, including zero numerators. -/
noncomputable section
namespace LocalComparison
open Real Set

def cost (u v : ℝ) : ℝ := u * log (u / v) - u + v
def hell (u v : ℝ) : ℝ := (√u - √v)^2
def factor (s K : ℝ) : ℝ := (1+s)*(1+2*s)/s * K^s

/-- The quadratic remainder on either side of the point 1, including 0. -/
theorem remainder {s K y : ℝ} (hs : 0 < s) (hK : 1 ≤ K)
    (hy : 0 ≤ y) (hyK : y^2 ≤ K) :
    y ^ (2+2*s) - 1 - (1+s)*(y^2-1) ≤ (1+s)*(1+2*s)*K^s*(y-1)^2 := by
  let A := (1+s)*(1+2*s)*K^s
  let F := fun x : ℝ => x ^ (2+2*s) - 1 - (1+s)*(x^2-1) - A*(x-1)^2
  let G := fun x : ℝ => (2+2*s) * x ^ (1+2*s) - 2*(1+s)*x - 2*A*(x-1)
  let H := fun x : ℝ => (2+2*s)*(1+2*s)*x^(2*s) - 2*(1+s) - 2*A
  have dF (x : ℝ) : HasDerivAt F (G x) x := by
    have dh := Real.hasDerivAt_rpow_const (x := x) (p := 2+2*s) (Or.inr (by linarith))
    have dx := hasDerivAt_id' x
    convert ((dh.sub_const 1).sub (((dx.pow 2).sub_const 1).const_mul (1+s))).sub
      (((dx.sub_const 1).pow 2).const_mul A) using 1
    simp only [G, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring_nf
  have dG (x : ℝ) : HasDerivAt G (H x) x := by
    have dh := Real.hasDerivAt_rpow_const (x := x) (p := 1+2*s) (Or.inr (by linarith))
    have dx := hasDerivAt_id' x
    convert ((dh.const_mul (2+2*s)).sub (dx.const_mul (2*(1+s)))).sub
      ((dx.sub_const 1).const_mul (2*A)) using 1
    dsimp [H]
    ring_nf
  have h0 : 0 ≤ K := by linarith
  have h1 : 1 ≤ √K := by simpa using Real.sqrt_le_sqrt hK
  have h2 : y ≤ √K := by nlinarith [Real.sq_sqrt h0, Real.sqrt_nonneg K]
  have hH (x : ℝ) (hx : x ∈ Icc 0 (√K)) : H x ≤ 0 := by
    have hx2 : x^2 ≤ K := by nlinarith [hx.1, hx.2, Real.sq_sqrt h0]
    have hr : x^(2*s) ≤ K^s := by
      have hid := Real.rpow_natCast_mul hx.1 2 s
      norm_num at hid
      rw [hid]
      exact Real.rpow_le_rpow (sq_nonneg _) hx2 hs.le
    dsimp [H, A]
    linarith only [mul_le_mul_of_nonneg_left hr
      (show 0 ≤ (2+2*s)*(1+2*s) by positivity), hs]
  have hG : AntitoneOn G (Icc 0 (√K)) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (f' := H) (convex_Icc _ _)
      (fun x _ => (dG x).continuousAt.continuousWithinAt)
      (fun x _ => (dG x).hasDerivWithinAt) (fun x hx => hH x (interior_subset hx))
  have hG1 : G 1 = 0 := by simp [G]; ring
  have hF1 : F 1 = 0 := by simp [F]
  have hF : F y ≤ F 1 := by
    rcases le_total y 1 with h | h
    · have hm : MonotoneOn F (Icc 0 1) := by
        apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := G) (convex_Icc _ _)
          (fun x _ => (dF x).continuousAt.continuousWithinAt)
          (fun x _ => (dF x).hasDerivWithinAt)
        intro x hx
        have hx' : x ∈ Icc (0 : ℝ) 1 := interior_subset hx
        exact hG1 ▸ hG ⟨hx'.1, hx'.2.trans h1⟩ ⟨zero_le_one,h1⟩ hx'.2
      exact hm ⟨hy,h⟩ ⟨zero_le_one,le_rfl⟩ h
    · have hm : AntitoneOn F (Icc 1 (√K)) := by
        apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := G) (convex_Icc _ _)
          (fun x _ => (dF x).continuousAt.continuousWithinAt)
          (fun x _ => (dF x).hasDerivWithinAt)
        intro x hx
        have hx' : x ∈ Icc 1 (√K) := interior_subset hx
        exact hG1 ▸ hG ⟨zero_le_one,h1⟩ ⟨zero_le_one.trans hx'.1,hx'.2⟩ hx'.1
      exact hm ⟨le_rfl,h1⟩ ⟨h,h2⟩ h
  exact sub_nonpos.mp (hF.trans_eq hF1)

/-- Entropy duality on a single symbol. -/
theorem dual {u q : ℝ} (hu : 0 ≤ u) (hq : 0 < q) (z : ℝ) :
    u * z ≤ cost u q + q * (exp z - 1) := by
  rcases hu.eq_or_lt with rfl | hu
  · simp only [cost, zero_mul, sub_zero, zero_add]
    linarith [mul_pos hq (exp_pos z)]
  have hh := mul_le_mul_of_nonneg_left
    (log_le_sub_one_of_pos (div_pos (mul_pos hq (exp_pos z)) hu)) hu.le
  rw [Real.log_div (by positivity) hu.ne', Real.log_mul hq.ne' (exp_pos z).ne',
    Real.log_exp, mul_sub, mul_sub, mul_div_cancel₀ _ hu.ne'] at hh
  unfold cost
  rw [Real.log_div hu.ne' hq.ne']
  linarith

theorem sqrt_rescale {q v : ℝ} (hq : 0 ≤ q) (hv : 0 < v) :
    v * (√(q/v) - 1)^2 = hell q v := by
  unfold hell
  rw [Real.sqrt_div hq]
  have h : √v ≠ 0 := (Real.sqrt_pos.2 hv).ne'
  rw [show √q / √v - 1 = (√q - √v) / √v by field_simp,
    div_pow, Real.sq_sqrt hv.le, mul_div_cancel₀ _ hv.ne']

theorem hell_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 < v) :
    hell u v ≤ cost u v := by
  rcases hu.eq_or_lt with rfl | hu
  · simp [hell, cost, Real.sq_sqrt hv.le]
  have ht := dual hu.le hv (Real.log (u/v) / 2)
  have he : exp (Real.log (u/v) / 2) = √(u/v) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (div_pos hu hv)]
    congr 1
    ring
  rw [he] at ht
  rw [← sqrt_rescale hu.le hv]
  unfold cost at *
  have hs : v * √(u/v)^2 = u := by
    rw [Real.sq_sqrt (div_pos hu hv).le, mul_div_cancel₀ _ hv.ne']
  linarith only [ht, hs]

/-- Lemma 2 of the main draft. Zero reference weights require zero numerator.
When both vanish our real-valued cost is zero. -/
theorem scalar {s K u q v : ℝ} (hs : 0 < s) (hK : 1 ≤ K)
    (hu : 0 ≤ u) (hq : 0 ≤ q) (hv : 0 ≤ v) (hdom : q ≤ K * v)
    (hsupp : q = 0 → u = 0) :
    cost u v ≤ (1 + 1/s) * cost u q + factor s K * hell q v := by
  rcases hq.eq_or_lt with hq0 | hq
  · have hu0 := hsupp hq0.symm
    have hf : 1 ≤ factor s K := by
      have hf' : 1 ≤ (1+s)*(1+2*s)/s := by
        rw [le_div_iff₀ hs]
        nlinarith
      exact one_le_mul_of_one_le_of_one_le hf' (Real.one_le_rpow hK hs.le)
    rw [hu0, ← hq0]
    simp only [cost, zero_mul, sub_zero, zero_add, mul_zero, hell, Real.sqrt_zero,
      zero_sub, neg_sq, Real.sq_sqrt hv]
    exact le_mul_of_one_le_left hv hf
  have hv' : 0 < v := by
    rcases hv.eq_or_lt with h | h
    · rw [← h, mul_zero] at hdom
      exact (hq.not_ge hdom).elim
    · exact h
  have hratio := div_pos hq hv'
  have h1 := remainder hs hK (Real.sqrt_nonneg (q/v))
    (by rw [Real.sq_sqrt hratio.le]; exact (div_le_iff₀ hv').2 hdom)
  have hid : √(q/v) ^ (2+2*s) = q/v * exp (s * Real.log (q/v)) := by
    have ha := Real.rpow_natCast_mul (Real.sqrt_nonneg (q/v)) 2 (1+s)
    norm_num at ha
    rw [show (2:ℝ)+2*s = 2*(1+s) by ring, ha, Real.sq_sqrt hratio.le,
      Real.rpow_add hratio, Real.rpow_one, Real.rpow_def_of_pos hratio,
      mul_comm (Real.log _)]
  rw [hid, Real.sq_sqrt hratio.le] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 hv
  rw [show v * ((1+s)*(1+2*s)*K^s*(√(q/v)-1)^2) = s * factor s K * hell q v by
        rw [← sqrt_rescale hq.le hv']
        unfold factor
        field_simp] at h2
  rw [mul_sub, mul_sub, ← mul_assoc, mul_div_cancel₀ _ hv'.ne',
    mul_left_comm v (1+s), mul_sub v, mul_div_cancel₀ _ hv'.ne'] at h2
  have huq : cost u v = cost u q + u * Real.log (q/v) - q + v := by
    rcases hu.eq_or_lt with rfl | hu
    · simp [cost]
    unfold cost
    rw [Real.log_div hu.ne' hv'.ne', Real.log_div hu.ne' hq.ne',
      Real.log_div hq.ne' hv'.ne']
    ring
  have hdu := dual hu hq (s * Real.log (q/v))
  apply le_of_mul_le_mul_left _ hs
  rw [huq, mul_add s ((1 + 1 / s) * _), ← mul_assoc s (1 + 1 / s),
    mul_add s 1, mul_div_cancel₀ _ hs.ne']
  linarith only [h2, hdu]

theorem distance {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    |p - q| ≤ 2 * √q * √(hell p q) + hell p q := by
  unfold hell
  rw [Real.sqrt_sq_eq_abs, abs_sub_le_iff]
  constructor
  · linarith only [Real.sq_sqrt hp, Real.sq_sqrt hq,
      mul_le_mul_of_nonneg_left (le_abs_self (√p - √q)) (Real.sqrt_nonneg q)]
  · linarith only [Real.sq_sqrt hp, Real.sq_sqrt hq, sq_nonneg (√p - √q),
      mul_le_mul_of_nonneg_left (neg_le_abs (√p - √q)) (Real.sqrt_nonneg q)]

private theorem convert_distance {p q w Y : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hw : 0 ≤ w) (hY : 0 ≤ Y)
    (hd : |p-q| ≤ 2 * √(w*q) * √Y + Y) :
    hell p q ≤ (2+16*w)*Y := by
  have a := Real.sq_sqrt hp
  have b := Real.sq_sqrt hq
  have he : hell p q ≤ |p-q| := by
    unfold hell
    rcases le_total (√p) (√q) with h | h
    · linarith only [a, b, neg_le_abs (p-q), mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg p)]
    · linarith only [a, b, le_abs_self (p-q), mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg q)]
  by_cases h : |p-q| ≤ 2 * Y
  · linarith only [h, he, mul_nonneg hw hY]
  have hq' : 0 < q := by
    rcases hq.eq_or_lt with h0 | h0
    · rw [← h0, mul_zero, Real.sqrt_zero, mul_zero, zero_mul] at hd
      rw [← h0] at h
      linarith
    · exact h0
  have ht : |p-q| ≤ 4 * √(w*q) * √Y := by linarith
  have ht2 := pow_le_pow_left₀ (abs_nonneg _) ht 2
  rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hw hq), Real.sq_sqrt hY] at ht2
  have hsq : hell p q * q ≤ (p-q)^2 := by
    calc
      _ ≤ hell p q * (√p + √q)^2 := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        nlinarith only [b, a, hp, mul_nonneg (Real.sqrt_nonneg p) (Real.sqrt_nonneg q)]
      _ = (p-q)^2 := by
        unfold hell
        rw [← mul_pow, mul_comm, ← sq_sub_sq, a, b]
  apply le_of_mul_le_mul_right _ hq'
  linarith only [hsq, ht2, mul_nonneg hY hq]

/-- Hellinger transfer for one output symbol (Lemma 3). Index i can encode
the entire triple of reveal history, input site and input symbol. The weights
include the probability of the history and the absolute change of the target.
The last hypothesis is the triangle inequality after telescoping. -/
theorem transfer {ι : Type*} (s : Finset ι) (a p q : ι → ℝ)
    {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (ha : ∀ i, 0 ≤ a i) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hrow : ∑ i ∈ s, a i * q i ≤ w * v)
    (htel : |u-v| ≤ ∑ i ∈ s, a i * |p i - q i|) :
    hell u v ≤ (2+16*w) * ∑ i ∈ s, a i * hell (p i) (q i) := by
  have hn (i : ι) : 0 ≤ a i * hell (p i) (q i) := mul_nonneg (ha i) (sq_nonneg _)
  apply convert_distance hu hv hw (Finset.sum_nonneg fun i _ => hn i)
  have hc := Real.sum_sqrt_mul_sqrt_le s (fun i => mul_nonneg (ha i) (hq i)) hn
  refine htel.trans ?_
  calc
    _ ≤ ∑ i ∈ s, (2 * (√(a i * q i) * √(a i * hell (p i) (q i))) +
          a i * hell (p i) (q i)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Real.sqrt_mul (ha i), Real.sqrt_mul (ha i)]
      have hi := mul_le_mul_of_nonneg_left (distance (hp i) (hq i)) (ha i)
      nlinarith only [hi, congrArg (fun z => z * √(q i) * √(hell (p i) (q i)))
        (Real.sq_sqrt (ha i))]
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc]
      exact add_le_add_right (mul_le_mul_of_nonneg_left
        (hc.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hrow) (Real.sqrt_nonneg _)))
        (show (0:ℝ) ≤ 2 by norm_num)) _

/-- The squared triangle bound used before solving the linear system. -/
theorem two_steps {u q v : ℝ} (hu : 0 ≤ u) (hq : 0 ≤ q) (hsupp : q = 0 → u = 0) :
    hell u v ≤ 2 * cost u q + 2 * hell q v := by
  have hc : hell u q ≤ cost u q := by
    rcases hq.eq_or_lt with h | h
    · simp [hsupp h.symm, ← h, hell, cost]
    · exact hell_le hu h
  calc
    _ ≤ 2 * hell u q + 2 * hell q v := by
      unfold hell
      linarith only [sq_nonneg (√u - 2 * √q + √v)]
    _ ≤ _ := by linarith only [hc]

/-- The finite non-negative inverse argument in Proposition 4. The hypothesis on
N is the entrywise identity N = I + 2 N T. It is sufficient to check the
non-negative inverse directly, independently of how it was constructed. -/
theorem solve {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m l : ι → ℝ) (T N : ι → ι → ℝ)
    (hN : ∀ i j, 0 ≤ N i j)
    (inv : ∀ i j, N i j = (if i = j then 1 else 0) + 2 * ∑ k, N i k * T k j)
    (ineq : ∀ i, m i ≤ 2 * l i + 2 * ∑ j, T i j * m j) (i : ι) :
    m i ≤ 2 * ∑ j, N i j * l j := by
  have hm : (∑ k, N i k * m k) ≤
      (∑ k, N i k * (2 * l k + 2 * ∑ j, T k j * m j)) :=
    Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (ineq k) (hN i k)
  have hh : (∑ k, N i k * m k) =
      m i + 2 * ∑ k, N i k * ∑ j, T k j * m j := by
    calc
      _ = ∑ j, ((if i = j then (1:ℝ) else 0) + 2 * ∑ k, N i k * T k j) * m j :=
        Finset.sum_congr rfl fun j _ => congrArg (fun a => a * m j) (inv i j)
      _ = _ := by
        simp only [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ, if_true, mul_assoc, Finset.sum_mul,
          Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
  have hf : (∑ k, N i k * (2 * l k + 2 * ∑ j, T k j * m j)) =
      2 * ∑ k, N i k * l k + 2 * ∑ k, N i k * ∑ j, T k j * m j := by
    simp only [mul_add, mul_left_comm (N i _) 2, Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith only [hm, hh, hf]

/-- Local comparison for one output row. The last three estimates correspond
to data processing, transfer to the output, and the recurrence on active cells.
Here u, q, v record the original competitor, refreshed competitor and reference
probabilities of one symbol in each prefix history. Weights a include the
probability of the history. Sums range over symbols as well as histories. -/
theorem output_row {ι β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β]
    (a u q v : β → ℝ) (m l U : ι → ℝ) (T N : ι → ι → ℝ)
    {s K E : ℝ} (hs : 0 < s) (hK : 1 ≤ K)
    (ha : ∀ j, 0 ≤ a j) (hu : ∀ j, 0 ≤ u j) (hq : ∀ j, 0 ≤ q j) (hv : ∀ j, 0 ≤ v j)
    (hdom : ∀ j, q j ≤ K * v j) (hsupp : ∀ j, q j = 0 → u j = 0)
    (hU : ∀ i, 0 ≤ U i) (hN : ∀ i j, 0 ≤ N i j)
    (hinv : ∀ i j, N i j = (if i = j then 1 else 0) + 2 * ∑ k, N i k * T k j)
    (hdata : ∑ j, a j * cost (u j) (q j) ≤ E)
    (htrans : ∑ j, a j * hell (q j) (v j) ≤ ∑ i, U i * m i)
    (hm : ∀ i, m i ≤ 2 * l i + 2 * ∑ j, T i j * m j) :
    ∑ j, a j * cost (u j) (v j) ≤ (1 + 1/s) * E +
      2 * factor s K * ∑ j, (∑ i, U i * N i j) * l j := by
  have hK' : 0 < K := by linarith
  have hf : 0 ≤ factor s K := by unfold factor; positivity
  have hres : ∑ i, U i * m i ≤ 2 * ∑ j, (∑ i, U i * N i j) * l j := by
    refine (Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (solve m l T N hN hinv hm i) (hU i)).trans_eq ?_
    simp only [Finset.sum_mul, Finset.mul_sum, mul_left_comm (U _) 2, mul_assoc]
    rw [Finset.sum_comm]
  calc
    _ ≤ ∑ j, ((1+1/s)*(a j * cost (u j) (q j)) +
            factor s K * (a j * hell (q j) (v j))) := by
      refine Finset.sum_le_sum fun j _ => ?_
      apply (mul_le_mul_of_nonneg_left
        (scalar hs hK (hu j) (hq j) (hv j) (hdom j) (hsupp j)) (ha j)).trans_eq
      ring
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      refine add_le_add (mul_le_mul_of_nonneg_left hdata (by positivity)) ?_
      refine (mul_le_mul_of_nonneg_left (htrans.trans hres) hf).trans_eq ?_
      ring

/-- A bound on each column after summing output rows controls the joint cost.
The constant can depend on the input block but must be uniform over its cells. -/
theorem summed_columns {ι β : Type*} [Fintype ι] [Fintype β]
    (l : ι → ℝ) (G : β → ι → ℝ) (d : β → ℝ) (B : ι → ℝ) (D : ℝ)
    (hl : ∀ j, 0 ≤ l j) (chain : D = ∑ i, d i)
    (rows : ∀ i, d i ≤ ∑ j, G i j * l j)
    (columns : ∀ j, ∑ i, G i j ≤ B j) :
    D ≤ ∑ j, B j * l j := by
  rw [chain]
  refine (Finset.sum_le_sum fun i _ => rows i).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (columns j) (hl j)

end LocalComparison
