import Separation
import Abstain
import UnitProjection
import Terminal

/-!
# Deletion certificates on the abstaining branch

A node records the actual finite Gibbs model, an abstaining choice at
each vertex, a vector of coefficients and a bound on independent sets.
Only necessary conditions on one branch of a recursive proof are imposed.
The nodes can even have different live graphs, provided the size, rank
and cost relations below hold. This file does not construct a deletion
proof from an informal argument or assert that every induction has this form.
-/
noncomputable section
namespace ChoiceDeletion
open Real Finset EntropyBridge PairProjection

structure Node (A : Type) [Fintype A] where
  n : ℕ
  pos : 0 < n
  M : ChoiceLaw.Model (Fin n) A
  x : Fin n → A
  abstains : ∀ j, ∀ k ∈ M.N j, x j ≠ M.label j k
  C : Fin n → ℝ
  nonneg : ∀ i, 0 ≤ C i
  h : ℝ
  lower : 1 ≤ h
  upper : h ≤ n
  independent : ∀ S : Finset (Fin n), (∀ i ∈ S, ∀ j ∈ S, j ∉ M.N i) → (S.card : ℝ) ≤ h

variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]

def total (u : Node A) : ℝ := ∑ i, u.C i

def charge (u : Node A) (R : ℝ) : ℝ :=
  ∑ i, u.C i * kl (Mixing.point u.x) (refresh
    (fun y => Function.update y i (u.x i)) (Mixing.point u.x) (u.M.prob R))

theorem equal_cost (u : Node A) {R : ℝ} (hR : 1 ≤ R) :
    charge u R = total u * log (Fintype.card A) := by
  unfold charge total
  rw [sum_mul]
  exact sum_congr rfl fun i _ => by rw [Abstain.local_cost u.M hR u.x u.abstains i]

/-- Necessary branch data. The deletion cost inequality is imposed only on
the abstaining point mass. The projection has to hold for all competitors. -/
inductive Branch (m R : ℝ) : Node A → Prop where
  | terminal (u : Node A) (small : (u.n : ℝ) ≤ m) (a : A)
      (valid : Terminal.Weighted (u.M.prob R) a u.C) : Branch m R u
  | step (u : Node A) (r : Fin u.n → ℝ) (child : Fin u.n → Node A)
      (size : 1 < (u.n : ℝ)) (hr : ∀ i, 0 ≤ r i) (budget : 1 < ∑ i, r i)
      (proj : Projection (u.M.prob R) (fun i x => x i) r)
      (charge_bound : ∑ i, r i * charge (child i) R ≤ ((∑ i, r i) - 1) * charge u R)
      (smaller : ∀ i, 0 < r i → ((child i).n : ℝ) = (u.n : ℝ) - 1)
      (ranks : ∀ i, 0 < r i → (child i).h ≤ u.h)
      (sub : ∀ i, 0 < r i → Branch m R (child i)) : Branch m R u
  | split {q : ℕ} (u : Node A) (part : Fin q → Node A)
      (sizes : ∑ i, ((part i).n : ℝ) = u.n)
      (ranks : ∑ i, (part i).h = u.h)
      (budget : ∑ i, total (part i) ≤ total u)
      (sub : ∀ i, Branch m R (part i)) : Branch m R u

theorem reduce {m : ℝ} {u : Node A} (hB : 1001 ≤ (Fintype.card A : ℝ))
    (tree : Branch m (Mutual.reward (Fintype.card A)) u) :
    Deletion.Tree (GibbsTest (Fintype.card A)) m u.n u.h (total u) := by
  have hA' : 1 < (Fintype.card A : ℝ) := by linarith
  have hA : 1 < Fintype.card A := by exact_mod_cast hA'
  have hR := (Mutual.reward_properties hB).1
  induction tree with
  | terminal u small a valid =>
    refine Deletion.Tree.terminal (by exact_mod_cast u.pos) u.lower small ?_
    have bound := sum_le_sum (s := univ) fun i _ =>
      Terminal.coefficient_unit u.M hR hA a u.C u.nonneg valid i
    simpa [total] using bound
  | step u r child size hr budget proj cost smaller ranks _ ih =>
    refine Deletion.Tree.deletion r (fun i => (child i).h) (fun i => total (child i))
      (fun i j => j ∈ u.M.N i) rfl size u.lower u.upper hr
      (UnitProjection.unit u.M hR hA hr proj) ?_ u.independent budget ?_ ?_ ?_
    · intro i j hij
      exact GibbsTest.witnessed (u.M.law _ hR) (fun i x => x i) r hr proj i j hij
        (u.M.label i j) (u.M.label j i) (u.M.X_edge hij) (u.M.X_edge (u.M.symm i j hij))
    · exact fun i hi => ⟨zero_lt_one.trans_le (child i).lower, ranks i hi⟩
    · simp only [equal_cost _ hR, ← mul_assoc, ← sum_mul] at cost
      exact (mul_le_mul_iff_left₀ (log_pos hA')).mp cost
    · intro i hi
      rw [← smaller i hi]
      exact ih i hi
  | split u part sizes ranks budget _ ih =>
    exact Deletion.Tree.split (fun i => ((part i).n : ℝ)) (fun i => (part i).h)
      (fun i => total (part i)) (by exact_mod_cast u.pos) (zero_lt_one.trans_le u.lower)
      (fun i => by change 0 < ((part i).n : ℝ); exact_mod_cast (part i).pos)
      (fun i => zero_lt_one.trans_le (part i).lower) sizes ranks budget ih

/-- A lower bound on the average coefficient of a certificate, in terms
of the live graph's independence number h and the terminal size bound m. -/
theorem lower {m : ℝ} {u : Node A} (hB : 1001 ≤ (Fintype.card A : ℝ))
    (hm : 1 ≤ m) (hsize : (u.n : ℝ) / u.h ≤ Fintype.card A)
    (tree : Branch m (Mutual.reward (Fintype.card A)) u) :
    ((u.n : ℝ) / u.h) ^ (1/5 : ℝ) / (3 * exp (11/10) * m) ≤ total u / u.n :=
  gibbs_lower hB hm (by exact_mod_cast u.pos) (zero_lt_one.trans_le u.lower)
    hsize (reduce hB tree)

/- The size restriction follows from the number of choices and the
independent set bound stored in the root node. -/
omit [DecidableEq A] in
theorem ratio (u : Node A) : (u.n : ℝ) / u.h ≤ Fintype.card A := by
  classical
  let F : Finset (Finset (Fin u.n)) := univ.filter (Separation.Independent u.M.N)
  have hF : F.Nonempty := ⟨∅, mem_filter.mpr ⟨mem_univ _, by simp [Separation.Independent]⟩⟩
  obtain ⟨S, hS, hmax⟩ := exists_max_image F Finset.card hF
  have hs := (mem_filter.mp hS).2
  have hi : Separation.IndependenceNumber u.M.N S.card :=
    ⟨⟨S, hs, rfl⟩, fun T ht => hmax T (mem_filter.mpr ⟨mem_univ _, ht⟩)⟩
  have hd (i : Fin u.n) : (u.M.N i).card ≤ Fintype.card A - 1 := by
    have hp : (u.M.N i).card + 1 ≤ Fintype.card A := by
      exact_mod_cast (show ((u.M.N i).card : ℝ) + 1 ≤ Fintype.card A by linarith [u.M.degree i])
    omega
  have hb := Separation.greedy_size u.M.N u.M.simple (fun i j h => u.M.symm j i h) hd hi
  have hpos : 0 < Fintype.card A := Fintype.card_pos
  rw [Nat.sub_add_cancel hpos] at hb
  rw [div_le_iff₀ (zero_lt_one.trans_le u.lower), mul_comm]
  exact (show (u.n : ℝ) ≤ (S.card : ℝ) * Fintype.card A by exact_mod_cast hb).trans
    (mul_le_mul_of_nonneg_right (u.independent S hs) (by positivity))

/-- A concrete coefficient of the deletion certificate must be large. -/
theorem some_large {m : ℝ} {u : Node A} (hB : 1001 ≤ (Fintype.card A : ℝ))
    (hm : 1 ≤ m) (tree : Branch m (Mutual.reward (Fintype.card A)) u) :
    ∃ i, ((u.n : ℝ) / u.h) ^ (1/5 : ℝ) / (3 * exp (11/10) * m) ≤ u.C i := by
  have ht := lower hB hm (ratio u) tree
  obtain ⟨i, _, hi⟩ := exists_max_image univ u.C ⟨⟨0, u.pos⟩, mem_univ _⟩
  refine ⟨i, ht.trans ?_⟩
  rw [div_le_iff₀ (show 0 < (u.n : ℝ) by exact_mod_cast u.pos), mul_comm]
  simpa [total] using sum_le_sum (s := univ) hi

end ChoiceDeletion
