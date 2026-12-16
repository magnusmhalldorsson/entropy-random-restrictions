import History
import Partition

/-!
# Summing block-by-block KL drops, and constructing reveal orders

A support need only be distinguished by the observed block coordinates.
Every ordinary permutation of the other free blocks gives a valid order
in the sense of the history estimates.
-/
noncomputable section
namespace Block
open EntropyBridge Finset

variable {Ω B A : Type*} [Fintype Ω] [Fintype B] [DecidableEq B] [DecidableEq A]
    {ρ π : Ω → ℝ}

theorem empty_residual (h : Supported ρ π) (v : B → Ω → A)
    (hv : ∀ x y, 0 < π x → 0 < π y → (∀ i, v i x = v i y) → x = y) :
    residual v ρ π ∅ = 0 := by
  classical
  have he (x y : Ω) (hx : 0 < π x) (hy : 0 < π y) :
      outside v ∅ x = outside v ∅ y ↔ id x = id y := by
    rw [Partition.outside_iff]
    exact ⟨fun hh => hv x y hx hy (fun i => hh i (notMem_empty _)), fun hh _ _ => by rw [id_eq, id_eq] at hh; rw [hh]⟩
  have hid : refresh id ρ π = ρ := by
    funext x
    have hm (r : Ω → ℝ) : marginal id r x = r x := by simp [marginal, sum_filter]
    simp only [refresh, id_eq, hm]
    rcases (h.left x).eq_or_lt with hx | hx
    · simp [← hx]
    · exact mul_div_cancel₀ _ (h.support x hx).ne'
  rw [EntropyBridge.residual, Partition.same_refresh h _ _ he, hid, kl_self]

theorem drop_chain [Fintype A] (h : Supported ρ π) (v : B → Ω → A)
    (hρ : ∑ x, ρ x = 1) (hπ : ∑ x, π x = 1)
    (hv : ∀ x y, 0 < π x → 0 < π y → (∀ i, v i x = v i y) → x = y)
    (d : B → ℝ)
    (hd : ∀ U : Finset B, ∀ i ∈ U, residual v ρ π U - residual v ρ π (U.erase i) ≤ d i) :
    kl ρ π ≤ ∑ i, d i := by
  have aux (U : Finset B) : residual v ρ π U ≤ ∑ i ∈ U, d i := by
    induction U using Finset.induction_on with
    | empty => rw [empty_residual h v hv, sum_empty]
    | @insert i U hi ih =>
      have step := hd (insert i U) i (mem_insert_self _ _)
      rw [erase_insert hi] at step
      rw [sum_insert hi]
      exact (sub_le_iff_le_add.mp step).trans (add_le_add le_rfl ih)
  rw [← residual_full h v (hρ.trans hπ.symm)]
  exact aux univ

namespace Order
variable {U : Finset B} {i : B}

/-- Sites that are still free immediately before visiting j. -/
def remaining (i j : B) : List B → Finset B
   | [] => {i}
   | a :: l => if j = a then insert i (a :: l).toFinset else remaining i j l

omit [Fintype B] in
theorem remaining_subset (i j : B) (l : List B) :
    remaining i j l ⊆ insert i l.toFinset := by
  induction l with
  | nil => simp [remaining]
  | cons a l ih =>
    intro z hz
    by_cases h : j = a
    · simpa [remaining,h] using hz
    · rw [remaining, if_neg h] at hz
      simpa only [List.toFinset_cons, mem_insert] using
        (show z = i ∨ z = a ∨ z ∈ l.toFinset from
          (mem_insert.mp (ih hz)).imp_right Or.inr)

omit [Fintype B] in
theorem remaining_present (i j : B) (l : List B) (hj : j ∈ l) :
    j ∈ remaining i j l := by
  induction l with
  | nil => simp at hj
  | cons a l ih =>
    by_cases h : j = a
    · simp [remaining, h]
    · rw [remaining, if_neg h]
      exact ih ((List.mem_cons.mp hj).resolve_left h)

omit [Fintype B] in
theorem remaining_target (i j : B) (l : List B) : i ∈ remaining i j l := by
  induction l with
  | nil => simp [remaining]
  | cons a l ih =>
    rw [remaining]
    split
    · exact mem_insert_self _ _
    · exact ih

omit [Fintype B] in
theorem remaining_path (i : B) (l : List B) (hn : l.Nodup) (hi : i ∉ l)
    (F : Finset B → ℝ) :
    F {i} - F (insert i l.toFinset) =
      ∑ j ∈ l.toFinset, (F ((remaining i j l).erase j) - F (remaining i j l)) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha,hn'⟩ := List.nodup_cons.mp hn
    have hia : i ≠ a := fun e => hi (List.mem_cons.mpr (Or.inl e))
    have hil : i ∉ l := fun h => hi (List.mem_cons.mpr (Or.inr h))
    have ha' : a ∉ l.toFinset := by simpa using ha
    have fhead : (remaining i a (a::l)).erase a = insert i l.toFinset := by
      rw [remaining, if_pos rfl, List.toFinset_cons, Finset.insert_comm,
        erase_insert (by simp [Ne.symm hia, ha'])]
    have ftail : (∑ j ∈ l.toFinset,
        (F ((remaining i j (a :: l)).erase j) - F (remaining i j (a :: l)))) =
        ∑ j ∈ l.toFinset, (F ((remaining i j l).erase j) - F (remaining i j l)) := by
      apply sum_congr rfl
      intro j hj
      have hne : j ≠ a := fun e => ha' (e ▸ hj)
      simp only [remaining, if_neg hne]
    rw [List.toFinset_cons, sum_insert ha', fhead, ftail, ← ih hn' hil,
      remaining, if_pos rfl, List.toFinset_cons]
    ring

omit [Fintype B] in
/-- Realise a prescribed list of successive reveals as a combinatorial order. -/
def ofList (hi : i ∈ U) (l : List B) (hn : l.Nodup) (he : l.toFinset = U.erase i) :
    Order U i where
  J := fun j => remaining i j l
  subset := by
    intro j _
    simpa only [he, insert_erase hi] using remaining_subset i j l
  present := by
    intro j hj
    exact remaining_present i j l (by simpa [← he] using hj)
  target := fun j _ => remaining_target i j l
  path := by
    intro F
    have hil : i ∉ l := by
      intro he'
      have hs : i ∈ l.toFinset := List.mem_toFinset.mpr he'
      rw [he] at hs
      exact notMem_erase i U hs
    simpa only [he, insert_erase hi] using remaining_path i l hn hil F

end Order
end Block
