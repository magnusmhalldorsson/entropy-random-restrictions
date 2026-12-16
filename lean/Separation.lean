import Deletion
import Mutual

/-!
# Two specialisations of the deletion obstruction

The input in each theorem is a tree recording the tests and costs on the
prescribed branch. These are lower bounds for the deletion proof, not lower
bounds on a mixing time. Neither theorem assumes an upper bound on the true
entropy tensorisation constant.
-/

noncomputable section
namespace Separation

open Real

/-- Whenever B ≥ 1001 and n/h ≤ B, the local reciprocity tests imply
a finite fifth-power bound. B = d+1 in the regular graph application. -/
theorem mutual_lower {B m n h W : ℝ} (hB : 1001 ≤ B) (hm : 1 ≤ m)
    (hn : 0 < n) (hh : 0 < h) (hsize : n/h ≤ B)
    (tree : Deletion.Tree (Mutual.EdgeTest B) m n h W) :
    (n/h) ^ (1/5 : ℝ) / (3 * exp (11/10) * m) ≤ W/n := by
  have cert : Deletion.Certificate (Mutual.edgeExponent B) m n h W :=
    tree.toCertificate (fun _ _ _ _ test => Mutual.edge_cap hB test)
  obtain ⟨hb, hb1⟩ := Mutual.exponent_range hB
  exact Mutual.fifth_power hB (div_pos hn hh) hsize hm
    (Deletion.average_lower hb hb1 hm hn hh cert)

section Graph

open Finset

/-- The graph is given by the open neighbourhood N i of each vertex. -/
def Independent {n : ℕ} (N : Fin n → Finset (Fin n)) (S : Finset (Fin n)) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, j ∉ N i

/-- The independence number is the largest size attained by an independent set. -/
def IndependenceNumber {n : ℕ} (N : Fin n → Finset (Fin n)) (h : ℕ) : Prop :=
  (∃ S, Independent N S ∧ S.card = h) ∧ (∀ S, Independent N S → S.card ≤ h)

/-- The closed neighbourhoods of a maximum independent set cover all vertices.
This proves n ≤ h(d+1) for every finite simple graph of maximum degree at most d. -/
theorem greedy_size {n d h : ℕ} (N : Fin n → Finset (Fin n))
    (simple : ∀ i, i ∉ N i) (symm : ∀ i j, i ∈ N j → j ∈ N i)
    (degree : ∀ i, (N i).card ≤ d) (rank : IndependenceNumber N h) :
    n ≤ h * (d+1) := by
  obtain ⟨⟨S, hs, hcard⟩, hmax⟩ := rank
  let closed := fun i => insert i (N i)
  have cover : univ ⊆ S.biUnion closed := by
    intro x _
    by_contra hx
    have hxs : x ∉ S := fun h =>
      hx (mem_biUnion.mpr ⟨x, h, mem_insert_self _ _⟩)
    have hn : ∀ i ∈ S, x ∉ N i := fun i hi hn' =>
      hx (mem_biUnion.mpr ⟨i, hi, mem_insert_of_mem hn'⟩)
    have hi : Independent N (insert x S) := by
      intro i hi j hj
      rcases mem_insert.mp hi with hix | his <;> rcases mem_insert.mp hj with hjx | hjs
      · subst i; subst j; exact simple _
      · subst i; exact fun h => hn _ hjs (symm _ _ h)
      · subst j; exact hn _ his
      · exact hs _ his _ hjs
    have hle := hmax _ hi
    rw [card_insert_of_notMem hxs, hcard] at hle
    exact Nat.not_succ_le_self _ hle
  calc
    n = (univ : Finset (Fin n)).card := by simp
    _ ≤ (S.biUnion closed).card := card_le_card cover
    _ ≤ S.card * (d+1) := card_biUnion_le_card_mul _ _ _ fun i _ =>
      (card_insert_le i (N i)).trans (Nat.add_le_add_right (degree i) 1)
    _ = h * (d+1) := by rw [hcard]

/-- Graph specialisation of the mutual-choice obstruction. The ratio bound
and the positivity of the independence number are derived from the graph. -/
theorem mutual_graph_lower {n d h : ℕ} {m W : ℝ} (N : Fin n → Finset (Fin n))
    (simple : ∀ i, i ∉ N i) (symm : ∀ i j, i ∈ N j → j ∈ N i)
    (degree : ∀ i, (N i).card = d) (rank : IndependenceNumber N h)
    (hd : 1000 ≤ d) (hn : 0 < n) (hm : 1 ≤ m)
    (tree : Deletion.Tree (Mutual.EdgeTest (d+1)) m n h W) :
    ((n : ℝ)/h) ^ (1/5 : ℝ) / (3 * exp (11/10) * m) ≤ W/n := by
  have hg := greedy_size N simple symm (fun i => (degree i).le) rank
  have hh : 0 < h := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz, zero_mul] at hg
    exact (not_le.mpr hn) hg
  have hh' : 0 < (h : ℝ) := by exact_mod_cast hh
  have hB : 1001 ≤ (d : ℝ)+1 := by exact_mod_cast Nat.add_le_add_right hd 1
  have hsize : (n : ℝ)/h ≤ (d : ℝ)+1 := by
    rw [div_le_iff₀ hh', mul_comm]
    exact_mod_cast hg
  exact mutual_lower hB hm (by exact_mod_cast hn) hh' hsize tree

end Graph

/-! ## The uniform three-label edge

With the colours fixed, the three events "left label zero", "right label
zero", "neither label zero" each have probability 1/3. Tilt their densities
by the factors 1+u, 1-u, 1. The row marginal sees factors 1+u and 1-u/2
with probabilities 1/3 and 2/3, respectively, and the opposite row sees
the same factors with u replaced by -u. The costs below omit the common
factor 1/3. The proof uses both signs of the perturbation and works without
a Taylor expansion.
-/

def G (x : ℝ) : ℝ := x * log x

def pairCost (u : ℝ) : ℝ := G (1+u) + G (1-u)

def rowCost (u : ℝ) : ℝ := G (1+u) + 2 * G (1-u/2)

/-- Projection restricted to the two tested rows, for every feasible tilt. -/
def LabelTest (r t : ℝ) : Prop :=
  ∀ u : ℝ, -1 < u → u < 1 →
    r * rowCost u + t * rowCost (-u) ≤ pairCost u

/-- A global lower tangent for x log x at any positive point y. -/
theorem tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x * log y + x - y ≤ G x := by
  have hl := log_le_sub_one_of_pos (div_pos hy hx)
  rw [log_div hy.ne' hx.ne', le_sub_iff_add_le, le_div_iff₀ hx] at hl
  unfold G
  linarith

/-- Two applications of the tangent inequality, at the midpoint and at 1. -/
theorem G_lower {u : ℝ} (hlo : -1 < u) (hhi : u < 1) :
    u + u^2/6 ≤ G (1+u) := by
  have hx : 0 < 1+u := by linarith
  have hy : 0 < 1+u/2 := by linarith
  have h1 := tangent hx hy
  have h2 := tangent hy one_pos
  rw [log_one, mul_zero, zero_add] at h2
  unfold G at h2
  apply (mul_le_mul_iff_right₀ hy).mp
  linarith only [mul_le_mul_of_nonneg_left h1 hy.le,
    mul_le_mul_of_nonneg_left h2 hx.le,
    mul_nonneg (sub_nonneg.mpr hhi.le) (sq_nonneg u)]

theorem pair_lower {u : ℝ} (hlo : -1 < u) (hhi : u < 1) :
    u^2/3 ≤ pairCost u := by
  have h := G_lower (u := -u) (by linarith) (by linarith)
  rw [← sub_eq_add_neg] at h
  unfold pairCost
  linarith only [h, G_lower hlo hhi]

/-- Summing the inequalities for opposite signs eliminates the asymmetry
between the two marginal divergences. -/
theorem symmetrised {r t u : ℝ} (test : LabelTest r t) (hu : 0 < u) (hu1 : u < 1) :
    (r+t) * (pairCost u + 2 * pairCost (u/2)) ≤ 2 * pairCost u := by
  have hp := test u (by linarith) hu1
  have hn := test (-u) (by linarith) (by linarith)
  rw [neg_neg] at hn
  unfold pairCost rowCost at *
  simp only [sub_neg_eq_add, ← sub_eq_add_neg, neg_div] at hp hn
  linarith only [hp, hn]

/-- A cap larger than 4/3 would force the same positive increment in the
normalised pair cost at every dyadic scale. -/
theorem label_cap {r t : ℝ} (test : LabelTest r t) : r+t ≤ 4/3 := by
  by_contra! bad
  let A := r+t
  have hA : 0 < A := by dsimp [A]; linarith
  have hd : 0 < 3*A-4 := by dsimp [A]; linarith
  let d := (3*A-4)/(3*A)
  have hd0 : 0 < d := div_pos hd (by positivity)
  have hdA : A*d = (3*A-4)/3 := by
    dsimp [d]
    field_simp
  have step : ∀ u : ℝ, 0 < u → u < 1 →
      d * u^2 ≤ pairCost u - 4 * pairCost (u/2) := by
    intro u hu hu1
    have h := symmetrised test hu hu1
    change A * _ ≤ _ at h
    have low := pair_lower (u := u) (by linarith) hu1
    apply (mul_le_mul_iff_right₀ hA).mp
    rw [← mul_assoc, hdA]
    linarith only [h, mul_le_mul_of_nonneg_left low hd.le]
  have growth : ∀ n : ℕ, ∀ u : ℝ, 0 < u → u < 1 →
      (n : ℝ) * d * u^2 ≤ pairCost u := by
    intro n
    induction n with
    | zero =>
      intro u hu hu1
      rw [Nat.cast_zero, zero_mul, zero_mul]
      exact le_trans (by positivity) (pair_lower (by linarith) hu1)
    | succ n ih =>
      intro u hu hu1
      rw [Nat.cast_succ]
      linarith only [step u hu hu1, ih (u/2) (by linarith) (by linarith)]
  obtain ⟨n, hn⟩ := exists_nat_gt (pairCost (1/2) / (d * (1/2)^2))
  rw [div_lt_iff₀ (by positivity)] at hn
  linarith only [hn, growth n (1/2) (by norm_num) (by norm_num)]

/-- The same recursive obstruction with fixed, uniform incidence constraints. -/
theorem label_lower {m n h W : ℝ} (hm : 1 ≤ m) (hn : 0 < n) (hh : 0 < h)
    (tree : Deletion.Tree LabelTest m n h W) :
    √(n/h) / (3 * exp 1 * m) ≤ W/n := by
  have cert : Deletion.Certificate (1/2) m n h W := by
    apply tree.toCertificate
    intro r t _ _ test
    rw [show (2 : ℝ) / (1 + 1 / 2) = 4 / 3 by norm_num]
    exact label_cap test
  rw [Real.sqrt_eq_rpow]
  exact Deletion.average_lower (by norm_num) (by norm_num) hm hn hh cert

end Separation
