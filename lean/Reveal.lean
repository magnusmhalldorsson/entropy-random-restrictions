import LocalComparison
import EntropyBridge

/-!
# Conditional probability telescoping for Lemma 3

H is a test on the state, for example the indicator of one target symbol.
The observation f records a prefix and g is the next observation. All sums
are finite. A baseline c may depend on the prefix and not on g.
-/
noncomputable section
namespace Reveal
open EntropyBridge Finset

variable {Ω I J : Type*} [Fintype Ω] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] {π ρ : Ω → ℝ}

def predict (π H : Ω → ℝ) (f : Ω → I) (i : I) :=
  ∑ x, given f π i x * H x

/- Neither a zero-probability history nor conditioning on one contributes
any mass to this identity. -/
omit [Fintype I] in
theorem fibre_average (h : ∀ x, 0 ≤ π x) (H : Ω → ℝ) (f : Ω → I) (i : I) :
    marginal f π i * predict π H f i = ∑ x with f x = i, π x * H x := by
  rw [predict, mul_sum, sum_filter]
  apply sum_congr rfl
  intro x _
  by_cases hx : f x = i
  · rcases (h x).eq_or_lt with hzero | hp
    · simp [given, hx, ← hzero]
    have hpos : 0 < marginal f π i := hp.trans_le (single_le_sum
      (fun z _ => h z) (mem_filter.mpr ⟨mem_univ _, hx⟩))
    rw [given, if_pos hx, if_pos hx, ← mul_assoc, mul_div_cancel₀ _ hpos.ne']
  · simp [given, hx]

omit [Fintype I] in
theorem tower (h : ∀ x, 0 ≤ π x) (H : Ω → ℝ) (f : Ω → I) (g : Ω → J) (i : I) :
    ∑ j, marginal g (given f π i) j * predict π H (fun x => (f x, g x)) (i,j) =
      predict π H f i := by
  simp_rw [marginal_given, div_mul_eq_mul_div, fibre_average h]
  simp only [div_eq_mul_inv, ← sum_mul]
  have hf (j : J) : (univ.filter fun x => (f x, g x) = (i,j)) =
      ((univ.filter fun x => f x = i).filter fun x => g x = j) := by
    ext x
    simp
  simp_rw [hf]
  rw [sum_fiberwise, sum_filter, sum_mul, predict]
  apply sum_congr rfl
  intro x _
  by_cases hx : f x = i <;> simp [given, hx, div_eq_mul_inv, mul_right_comm]

omit [Fintype I] in
theorem regroup (h : ∀ x, 0 ≤ ρ x) (f : Ω → I) (g : Ω → J) (i : I) (Z : J → ℝ) :
    marginal f ρ i * (∑ j, marginal g (given f ρ i) j * Z j) =
      ∑ x with f x = i, ρ x * Z (g x) := by
  rw [marginal_test]
  exact fibre_average h (fun x => Z (g x)) f i

theorem increment (h : Supported ρ π) (H : Ω → ℝ) (f : Ω → I) (g : Ω → J)
    (c : I → ℝ) :
    (∑ x, ρ x * predict π H (fun y => (f y, g y)) (f x, g x)) -
      (∑ x, ρ x * predict π H f (f x)) =
    ∑ i, marginal f ρ i * ∑ j,
      (marginal g (given f ρ i) j - marginal g (given f π i) j) *
      (predict π H (fun y => (f y, g y)) (i,j) - c i) := by
  rw [← sum_fiberwise univ f (fun x => ρ x * predict π H (fun y => (f y, g y)) (f x, g x)),
    ← marginal_test f ρ (predict π H f), ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  let Z (j : J) := predict π H (fun y => (f y, g y)) (i,j)
  have hh : (∑ x with f x = i, ρ x * predict π H (fun y => (f y, g y)) (f x, g x)) =
      marginal f ρ i * ∑ j, marginal g (given f ρ i) j * Z j := by
    rw [regroup h.left]
    exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]
  rw [hh, ← mul_sub]
  rcases ((h.map f).left i).eq_or_lt with he | he
  · simp only [← he, zero_mul]
  have hx := (h.map f).support i he
  simp only [mul_sub, sub_mul, sum_sub_distrib, ← sum_mul, marginal_sum,
    given_sum f ρ he, given_sum f π hx, tower h.right, sub_self, sub_zero]
  ring

/-- Conditional predictions before and after each observation are identified
with the successive terms of P. The right-hand side can now be bounded by
the row and column hypotheses of the manuscript. -/
theorem telescope (h : Supported ρ π) (H : Ω → ℝ) (f : ℕ → Ω → I) (g : ℕ → Ω → J)
    (c : ℕ → I → ℝ) (P : ℕ → Ω → ℝ) (n : ℕ)
    (before : ∀ k < n, ∀ x, P k x = predict π H (f k) (f k x))
    (after : ∀ k < n, ∀ x, P (k+1) x =
      predict π H (fun y => (f k y, g k y)) (f k x, g k x)) :
    (∑ x, ρ x * P n x) - (∑ x, ρ x * P 0 x) =
      ∑ k ∈ range n, ∑ i, marginal (f k) ρ i * ∑ j,
        (marginal (g k) (given (f k) ρ i) j - marginal (g k) (given (f k) π i) j) *
        (predict π H (fun y => (f k y, g k y)) (i,j) - c k i) := by
  rw [← sum_range_sub (fun k => ∑ x, ρ x * P k x) n]
  refine sum_congr rfl fun k hk => ?_
  simp only [before k (mem_range.mp hk), after k (mem_range.mp hk)]
  exact increment h H (f k) (g k) (c k)

/-- The one-symbol estimate from the telescope and the averaged row test.
Triples index the reveal step, its history and the newly revealed value. -/
theorem symbol_bound (h : Supported ρ π) (H : Ω → ℝ) (f : ℕ → Ω → I) (g : ℕ → Ω → J)
    (c : ℕ → I → ℝ) (P : ℕ → Ω → ℝ) (n : ℕ)
    (before : ∀ k < n, ∀ x, P k x = predict π H (f k) (f k x))
    (after : ∀ k < n, ∀ x, P (k+1) x =
      predict π H (fun y => (f k y, g k y)) (f k x, g k x))
    {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hu' : u = ∑ x, ρ x * P n x) (hv' : v = ∑ x, ρ x * P 0 x) :
    let S : Finset (ℕ × I × J) := range n ×ˢ (univ ×ˢ univ)
    let a := fun z : ℕ × I × J => marginal (f z.1) ρ z.2.1 *
      |predict π H (fun y => (f z.1 y, g z.1 y)) z.2 - c z.1 z.2.1|
    let p := fun z : ℕ × I × J => marginal (g z.1) (given (f z.1) ρ z.2.1) z.2.2
    let q := fun z : ℕ × I × J => marginal (g z.1) (given (f z.1) π z.2.1) z.2.2
    (∑ z ∈ S, a z * q z) ≤ w * v →
      LocalComparison.hell u v ≤ (2+16*w) * ∑ z ∈ S, a z * LocalComparison.hell (p z) (q z) := by
  intro S a p q row
  refine LocalComparison.transfer S a p q hu hv hw
    (fun z => mul_nonneg ((h.map (f z.1)).left z.2.1) (abs_nonneg _))
    (fun z => (((h.given (f z.1) z.2.1).map (g z.1)).left z.2.2))
    (fun z => (((h.given (f z.1) z.2.1).map (g z.1)).right z.2.2)) row ?_
  rw [hu', hv', telescope h H f g c P n before after]
  simp only [S, sum_product]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_of_nonneg ((h.map (f k)).left i)]
  apply le_trans (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) ((h.map (f k)).left i))
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [abs_mul]
  dsimp [a, p, q]
  exact le_of_eq (by ring)

end Reveal
