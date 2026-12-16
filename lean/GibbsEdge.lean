import Mutual

/-!
# A direct reciprocity test for mutual choices

The finite law is specified by expectations of the one-site heat-bath rule
against constants and indicators at another site. Only live edges appear.
A participant can also choose a pinned person, so the number of choices B
is fixed even when the number of live neighbours decreases.

No auxiliary law with a deleted reward is needed. The mixed moment bound
comes from applying the same one-site rule with a third participant fixed.
-/

noncomputable section
namespace GibbsEdge

open Finset

variable {Ω V : Type} [Fintype Ω] [DecidableEq V] {B R : ℝ}

/-- Number of live neighbours choosing i in configuration ω. -/
def incoming (N : V → Finset V) (X : V → V → Ω → ℝ) (i : V) (ω : Ω) : ℝ :=
  ∑ k ∈ N i, X k i ω

/-- Conditional probability that i chooses the live neighbour j. -/
def localProb (B R : ℝ) (N : V → Finset V) (X : V → V → Ω → ℝ) (i j : V)
    (ω : Ω) : ℝ :=
  (1 + (R-1) * X j i ω) / (B + (R-1) * incoming N X i ω)

/-- The two local identities are consequences of the Gibbs conditional
probabilities. The proof only needs these first and mixed moments. -/
structure Law (Ω V : Type) [Fintype Ω] [DecidableEq V] (B R : ℝ) where
  w : Ω → ℝ
  N : V → Finset V
  X : V → V → Ω → ℝ
  simple : ∀ i, i ∉ N i
  symm : ∀ i j, j ∈ N i → i ∈ N j
  degree : ∀ i, ((N i).card : ℝ) ≤ B-1
  binary : ∀ i j ω, X i j ω = 0 ∨ X i j ω = 1
  nonneg : ∀ ω, 0 ≤ w ω
  total : (∑ ω, w ω) = 1
  spec : ∀ i j, j ∈ N i →
    ∑ ω, w ω * X i j ω = ∑ ω, w ω * localProb B R N X i j ω
  spec_pair : ∀ i j l m, j ∈ N i → l ≠ i →
    ∑ ω, w ω * (X i j ω * X l m ω) =
      ∑ ω, w ω * (localProb B R N X i j ω * X l m ω)

namespace Law

variable (μ : Law Ω V B R)

/-- One directed choice probability. -/
def p (i j : V) : ℝ := ∑ ω, μ.w ω * μ.X i j ω

/-- Probability of a reciprocal choice. -/
def e (i j : V) : ℝ := ∑ ω, μ.w ω * (μ.X i j ω * μ.X j i ω)

def mixed (i j l m : V) : ℝ := ∑ ω, μ.w ω * (μ.X i j ω * μ.X l m ω)

theorem X_nonneg (i j : V) (ω : Ω) : 0 ≤ μ.X i j ω := by
  rcases μ.binary i j ω with h | h <;> simp [h]

theorem incoming_nonneg (i : V) (ω : Ω) : 0 ≤ incoming μ.N μ.X i ω :=
  sum_nonneg fun k _ => μ.X_nonneg k i ω

theorem p_nonneg (i j : V) : 0 ≤ μ.p i j :=
  sum_nonneg fun ω _ => mul_nonneg (μ.nonneg ω) (μ.X_nonneg i j ω)

theorem mixed_nonneg (i j l m : V) : 0 ≤ μ.mixed i j l m :=
  sum_nonneg fun ω _ => mul_nonneg (μ.nonneg ω)
    (mul_nonneg (μ.X_nonneg i j ω) (μ.X_nonneg l m ω))

end Law

namespace Law

variable (μ : Law Ω V B R)

theorem denom_pos (hB : 0 < B) (hR : 1 ≤ R) (i : V) (ω : Ω) :
    0 < B + (R-1) * incoming μ.N μ.X i ω :=
  add_pos_of_pos_of_nonneg hB
    (mul_nonneg (sub_nonneg.mpr hR) (μ.incoming_nonneg i ω))

theorem local_upper (hB : 0 < B) (hR : 1 ≤ R) (i j : V) (ω : Ω) :
    B * localProb B R μ.N μ.X i j ω ≤ 1 + (R-1) * μ.X j i ω := by
  have ht := sub_nonneg.mpr hR
  have hp : 0 ≤ 1 + (R-1) * μ.X j i ω :=
    add_nonneg zero_le_one (mul_nonneg ht (μ.X_nonneg j i ω))
  unfold localProb
  rw [← mul_div_assoc, div_le_iff₀ (μ.denom_pos hB hR i ω)]
  linarith only [mul_nonneg hp (mul_nonneg ht (μ.incoming_nonneg i ω))]

theorem p_upper (hB : 0 < B) (hR : 1 ≤ R) {i j : V} (hij : j ∈ μ.N i) :
    B * μ.p i j ≤ 1 + (R-1) * μ.p j i := by
  unfold p
  rw [μ.spec i j hij, mul_sum, mul_sum]
  calc
    _ ≤ ∑ ω, (μ.w ω + (R-1) * (μ.w ω * μ.X j i ω)) := by
      apply sum_le_sum
      intro ω _
      linarith only [mul_le_mul_of_nonneg_left (μ.local_upper hB hR i j ω) (μ.nonneg ω)]
    _ = _ := by rw [sum_add_distrib, μ.total]

theorem p_bound (hB : 0 < B) (hR : 1 ≤ R) (hBR : R < B)
    {i j : V} (hij : j ∈ μ.N i) : μ.p i j ≤ 1 / (B-R) :=
  (Mutual.marginal_bound hR hBR (μ.p_nonneg i j) (μ.p_nonneg j i)
    (μ.p_upper hB hR hij) (μ.p_upper hB hR (μ.symm i j hij))).1

theorem incoming_bound (hB : 0 < B) (hR : 1 ≤ R) (hsmall : 2*R ≤ B)
    (i : V) : ∑ ω, μ.w ω * incoming μ.N μ.X i ω ≤ 2 := by
  have hBR : R < B := by linarith
  unfold incoming
  simp only [mul_sum]
  rw [sum_comm]
  exact Mutual.incoming_bound (μ.N i) (fun j => μ.p j i) hBR hsmall
    (by linarith [μ.degree i]) (fun j hj => μ.p_bound hB hR hBR (μ.symm i j hj))

/-- Updating the first site leaves the indicator at any other site unchanged. -/
theorem mixed_upper (hB : 0 < B) (hR : 1 ≤ R) {i j l : V}
    (hij : j ∈ μ.N i) (hli : l ≠ i) (m : V) :
    B * μ.mixed i j l m ≤ μ.p l m + (R-1) * μ.mixed j i l m := by
  unfold mixed p
  rw [μ.spec_pair i j l m hij hli, mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro ω _
  linarith only [mul_le_mul_of_nonneg_left (μ.local_upper hB hR i j ω)
    (mul_nonneg (μ.nonneg ω) (μ.X_nonneg l m ω))]

/-- Symmetrise the two mixed-moment bounds without dividing by p(l,m),
which might a priori be zero. -/
theorem mixed_bound (hB : 0 < B) (hR : 1 ≤ R) (hBR : R < B) {i j l : V}
    (hij : j ∈ μ.N i) (hli : l ≠ i) (hlj : l ≠ j) (m : V) :
    μ.mixed i j l m ≤ μ.p l m / (B-R) := by
  have hi := μ.mixed_upper hB hR hij hli m
  have hj := μ.mixed_upper hB hR (μ.symm i j hij) hlj m
  rcases le_total (μ.mixed i j l m) (μ.mixed j i l m) with h | h
  · apply h.trans
    apply (le_div_iff₀ (sub_pos.mpr hBR)).2
    linarith only [hj, mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hR),
      μ.mixed_nonneg j i l m]
  · apply (le_div_iff₀ (sub_pos.mpr hBR)).2
    linarith only [hi, mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hR),
      μ.mixed_nonneg i j l m]

/-- The contribution of j itself is exactly p(j,i). Every other incoming
choice can be bounded after multiplying by the indicator of j choosing i. -/
theorem mixed_incoming (hB : 0 < B) (hR : 1 ≤ R) (hsmall : 2*R ≤ B)
    {i j : V} (hij : j ∈ μ.N i) :
    ∑ ω, μ.w ω * (incoming μ.N μ.X i ω * μ.X j i ω) ≤ 3 * μ.p j i := by
  have hBR : R < B := by linarith
  have hji : j ≠ i := fun h => μ.simple i (h ▸ hij)
  have hp := μ.p_nonneg j i
  have hself : μ.mixed j i j i = μ.p j i := by
    apply sum_congr rfl
    intro ω _
    rcases μ.binary j i ω with h | h <;> simp [h]
  let S := (μ.N i).erase j
  have ho : ∑ k ∈ S, μ.mixed k i j i ≤ 2 * μ.p j i := by
    calc
      _ ≤ ∑ _k ∈ S, μ.p j i / (B-R) := by
        apply sum_le_sum
        intro k hk
        obtain ⟨hkj, hki⟩ := mem_erase.mp hk
        exact μ.mixed_bound hB hR hBR (μ.symm i k hki) hkj.symm hji i
      _ = S.card * μ.p j i / (B-R) := by
        rw [sum_const, nsmul_eq_mul, ← mul_div_assoc]
      _ ≤ 2 * μ.p j i := by
        have hcard : (S.card : ℝ) ≤ B-1 :=
          le_trans (Nat.cast_le.mpr (card_le_card (erase_subset j (μ.N i)))) (μ.degree i)
        rw [div_le_iff₀ (sub_pos.mpr hBR)]
        linarith only [mul_le_mul_of_nonneg_right hcard hp,
          mul_le_mul_of_nonneg_right hsmall hp, hp]
  unfold incoming
  simp only [sum_mul, mul_sum]
  rw [sum_comm]
  change ∑ k ∈ μ.N i, μ.mixed k i j i ≤ _
  rw [← sum_erase_add _ _ hij, hself]
  change (∑ k ∈ S, μ.mixed k i j i) + μ.p j i ≤ _
  linarith only [ho]

/-- A pointwise lower bound on the reciprocal conditional denominator. -/
theorem inverse_lower (hB : 0 < B) (hR : 1 ≤ R) (i : V) (ω : Ω) :
    1 - (R/B) * incoming μ.N μ.X i ω ≤
      B * (1 / (B + (R-1) * incoming μ.N μ.X i ω)) := by
  have hs := μ.incoming_nonneg i ω
  have ha : 0 ≤ R/B := div_nonneg (by linarith) hB.le
  have he := congrArg (fun t => t * incoming μ.N μ.X i ω) (div_mul_cancel₀ R hB.ne')
  dsimp only at he
  rw [mul_one_div, le_div_iff₀ (μ.denom_pos hB hR i ω)]
  linarith only [he, hs,
    mul_nonneg (mul_nonneg ha (sub_nonneg.mpr hR)) (sq_nonneg (incoming μ.N μ.X i ω))]

theorem local_lower (hB : 0 < B) (hR : 1 ≤ R) (i j : V) (ω : Ω) :
    1 - (R/B) * incoming μ.N μ.X i ω ≤ B * localProb B R μ.N μ.X i j ω := by
  apply (μ.inverse_lower hB hR i ω).trans
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hR) (μ.X_nonneg j i ω)))
    (μ.denom_pos hB hR i ω).le) hB.le

theorem p_lower (hB : 0 < B) (hR : 1 ≤ R) (hsmall : 2*R ≤ B)
    {i j : V} (hij : j ∈ μ.N i) : 1 - 2*(R/B) ≤ B * μ.p i j := by
  have ha : 0 ≤ R/B := div_nonneg (by linarith) hB.le
  calc
    _ ≤ 1 - (R/B) * ∑ ω, μ.w ω * incoming μ.N μ.X i ω := by
      linarith only [mul_le_mul_of_nonneg_left (μ.incoming_bound hB hR hsmall i) ha]
    _ = ∑ ω, (μ.w ω - (R/B) * (μ.w ω * incoming μ.N μ.X i ω)) := by
      rw [sum_sub_distrib, μ.total, mul_sum]
    _ ≤ B * μ.p i j := by
      rw [p, μ.spec i j hij, mul_sum]
      apply sum_le_sum
      intro ω _
      linarith only [mul_le_mul_of_nonneg_left (μ.local_lower hB hR i j ω) (μ.nonneg ω)]

/-- If j chooses i, the numerator for the choice i → j is precisely R.
Otherwise both sides of this indicator-weighted inequality vanish. -/
theorem reciprocal_local (hB : 0 < B) (hR : 1 ≤ R) (i j : V) (ω : Ω) :
    R * (μ.X j i ω - (R/B) * (incoming μ.N μ.X i ω * μ.X j i ω)) ≤
      B * (localProb B R μ.N μ.X i j ω * μ.X j i ω) := by
  unfold localProb
  rcases μ.binary j i ω with hz | ho
  · simp [hz]
  · rw [ho, mul_one, mul_one, mul_one, add_sub_cancel]
    exact (mul_le_mul_of_nonneg_left (μ.inverse_lower hB hR i ω)
      (show 0 ≤ R by linarith)).trans (le_of_eq (by ring))

/-- Apply the local law to the reverse-choice indicator, then use the mixed
incoming-moment estimate. All expectations are under the original law. -/
theorem reciprocal_lower (hB : 0 < B) (hR : 1 ≤ R) (hsmall : 2*R ≤ B)
    {i j : V} (hij : j ∈ μ.N i) :
    R * ((1 - 3*(R/B)) * μ.p j i) ≤ B * μ.e i j := by
  have hji : j ≠ i := fun h => μ.simple i (h ▸ hij)
  have hr : 0 ≤ R := by linarith
  have ha : 0 ≤ R/B := div_nonneg hr hB.le
  calc
    _ ≤ R * (μ.p j i - (R/B) *
        ∑ ω, μ.w ω * (incoming μ.N μ.X i ω * μ.X j i ω)) := by
      apply mul_le_mul_of_nonneg_left _ hr
      linarith only [mul_le_mul_of_nonneg_left (μ.mixed_incoming hB hR hsmall hij) ha]
    _ ≤ B * μ.e i j := by
      unfold p e
      rw [μ.spec_pair i j j i hij hji, mul_sum, ← sum_sub_distrib, mul_sum, mul_sum]
      apply sum_le_sum
      intro ω _
      linarith only [mul_le_mul_of_nonneg_left (μ.reciprocal_local hB hR i j ω) (μ.nonneg ω)]

end Law

/-- Both marginal upper bounds and the joint lower bound needed by the
reciprocal-event projection test, directly from finite Gibbs identities. -/
theorem edge_bounds (μ : Law Ω V B R) (hB : 1001 ≤ B) (hR : 1 ≤ R)
    (hc : R^3 = B) {i j : V} (hij : j ∈ μ.N i) :
    μ.p i j ≤ 1/(B-R) ∧ μ.p j i ≤ 1/(B-R) ∧
    R / B^2 * (1 - 5*(R/B)) ≤ μ.e i j := by
  have hb : 0 < B := by linarith
  have hr : 0 < R := by linarith
  have ha : R/B < 1/100 := Mutual.cubic_cutoff (by linarith) hR hc
  have hs : 2*R ≤ B := by linarith only [(div_lt_iff₀ hb).mp ha, hb]
  have hbr : R < B := by linarith
  have hji := μ.symm i j hij
  refine ⟨μ.p_bound hb hR hbr hij, μ.p_bound hb hR hbr hji, ?_⟩
  have hp := μ.p_lower hb hR hs hji
  have he := μ.reciprocal_lower hb hR hs hij
  rw [div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hb)]
  linarith only [mul_le_mul_of_nonneg_left he hb.le,
    mul_le_mul_of_nonneg_left hp (mul_nonneg hr.le (show 0 ≤ 1 - 3*(R/B) by linarith)),
    mul_nonneg hr.le (sq_nonneg (R/B))]

end GibbsEdge
