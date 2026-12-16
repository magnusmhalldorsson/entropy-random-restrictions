import DropChain
import CellCost

/-!
# Prefix costs for one common reveal order

At the disclosure of i the set J i is the set of still-free sites,
including i. All prefixes use the same order. Costs are averaged over
the competitor before summing over sites and symbols.
-/
noncomputable section
namespace Prefix
open Finset EntropyBridge LocalComparison Block

structure Order (V : Type) [Fintype V] [DecidableEq V] where
  J : V → Finset V
  earlier : V → Finset V
  present : ∀ i, i ∈ J i
  before : ∀ i, ∀ j ∈ earlier i, i ∈ J j ∧ i ≠ j
  path : ∀ i, ∀ F : Finset V → ℝ, F (J i) - F univ =
    ∑ j ∈ earlier i, (F ((J j).erase j) - F (J j))
  total : ∀ F : Finset V → ℝ, F ∅ - F univ =
    ∑ j, (F ((J j).erase j) - F (J j))

variable {V Ω : Type} [Fintype V] [DecidableEq V] [Fintype Ω]
  {ρ π : Ω → ℝ}

def u (o : Order V) (v : V → Ω → V) (ρ π : Ω → ℝ) (d : V × V) :=
  ∑ x, ρ x * cost (prob v ρ (o.J d.1) d.1 x d.2) (prob v π (o.J d.1) d.1 x d.2)

theorem u_nonneg (o : Order V) (v : V → Ω → V) (h : Supported ρ π) (d : V × V) :
    0 ≤ u o v ρ π d := by
  refine sum_nonneg fun x _ => mul_nonneg (h.left x) ?_
  have hp := p_support h v (o.J d.1) d.1 x
  rcases (hp.right d.2).eq_or_lt with hz | hd
  · have he := le_antisymm (not_lt.mp fun hx => (hp.support d.2 hx).ne hz) (hp.left d.2)
    simp [he, ← hz, cost]
  · exact (sq_nonneg _).trans (hell_le (hp.left _) hd)

theorem u_step (o : Order V) (v : V → Ω → V) (h : Supported ρ π) (i : V) :
    ∑ a, u o v ρ π (i,a) =
      residual v ρ π (o.J i) - residual v ρ π ((o.J i).erase i) :=
  (cost_drop h v (o.J i) i).symm

theorem u_sum (o : Order V) (v : V → Ω → V) (h : Supported ρ π)
    (hρ : ∑ x, ρ x = 1) (hπ : ∑ x, π x = 1)
    (hv : ∀ x y, (∀ i, v i x = v i y) → x = y) :
    ∑ d, u o v ρ π d = kl ρ π := by
  rw [Fintype.sum_prod_type]
  simp_rw [u_step o v h]
  have ht := o.total (fun U => -residual v ρ π U)
  simp only [empty_residual h v (fun x y _ _ => hv x y), residual_full h v (hρ.trans hπ.symm),
    neg_sub_neg, neg_zero, zero_sub, neg_neg] at ht
  exact ht.symm

namespace Order
omit [Fintype V] in
/-- Insert a new first step before a schedule on the remaining sites. -/
theorem schedule (S : Finset V) :
    ∃ J P : V → Finset V, (∀ i ∈ S, i ∈ J i) ∧ (∀ i ∈ S, P i ⊆ S) ∧
      (∀ i ∈ S, ∀ j ∈ P i, i ∈ J j ∧ i ≠ j) ∧
      (∀ i ∈ S, ∀ F : Finset V → ℝ,
        F (J i) - F S = ∑ j ∈ P i, (F ((J j).erase j) - F (J j))) ∧
      (∀ F : Finset V → ℝ, F ∅ - F S = ∑ j ∈ S, (F ((J j).erase j) - F (J j))) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => ∅, fun _ => ∅, by simp⟩
  | @insert a S ha ih =>
    obtain ⟨J, P, pres, sub, earlier, path, total⟩ := ih
    let J' (i : V) := if i = a then insert a S else J i
    let P' (i : V) := if i = a then ∅ else insert a (P i)
    have same (i : V) (hi : i ∈ S) : J' i = J i :=
      if_neg (fun h : i = a => ha (h ▸ hi))
    have prev (i : V) (hi : i ∈ S) : P' i = insert a (P i) :=
      if_neg (fun h : i = a => ha (h ▸ hi))
    have decomp (T : Finset V) (ht : T ⊆ S) (F : Finset V → ℝ) :
        (∑ j ∈ insert a T, (F ((J' j).erase j) - F (J' j))) =
        (F S - F (insert a S)) + ∑ j ∈ T, (F ((J j).erase j) - F (J j)) := by
      rw [sum_insert (fun h => ha (ht h)), show J' a = insert a S by simp [J'], erase_insert ha]
      exact congrArg (_ + ·) (sum_congr rfl fun j hj => by rw [same j (ht hj)])
    refine ⟨J', P', ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl | hh
      · simp [J']
      · rw [same i hh]
        exact pres i hh
    · intro i hi
      rcases mem_insert.mp hi with rfl | hh
      · simp [P']
      · rw [prev i hh]
        exact insert_subset_insert a (sub i hh)
    · intro i hi j hj
      rcases mem_insert.mp hi with rfl | hh
      · simp [P'] at hj
      rw [prev i hh] at hj
      rcases mem_insert.mp hj with rfl | ht
      · exact ⟨by simpa [J'] using mem_insert_of_mem hh, fun h => ha (h ▸ hh)⟩
      · rw [same j (sub i hh ht)]
        exact earlier i hh j ht
    · intro i hi F
      rcases mem_insert.mp hi with rfl | hh
      · simp [J', P']
      · rw [same i hh, prev i hh, decomp (P i) (sub i hh), ← path i hh F]
        ring
    · intro F
      rw [decomp S (Subset.rfl), ← total F]
      ring

theorem exists_order (V : Type) [Fintype V] [DecidableEq V] : Nonempty (Order V) := by
  obtain ⟨J,P,ha,_,hb,hc,hd⟩ := schedule (univ : Finset V)
  exact ⟨⟨J,P,fun i => ha i (mem_univ _),fun i => hb i (mem_univ _),
    fun i => hc i (mem_univ _),hd⟩⟩

def mkOrder (V : Type) [Fintype V] [DecidableEq V] : Order V :=
  Classical.choice (exists_order V)

end Order
end Prefix
