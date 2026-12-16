import Separation
import Abstain
import UnitProjection
import Terminal

/-!
# Live graphs of the mutual-choice deletion proof

We keep the original alphabet at every vertex even when a site is pinned.
The rank is the actual maximum size of an independent set.
-/
noncomputable section
namespace Live
open ChoiceLaw Finset
variable {V A : Type} [Fintype V] [Fintype A] [DecidableEq V] (M : Model V A)

/-- Induce the graph on the sites still present. Labels do not change. -/
def induce (S : Finset V) : Model S A where
  N i := (M.N i).subtype (· ∈ S)
  label i j := M.label i j
  simple i := fun h => M.simple i (mem_subtype.mp h)
  symm i j h := mem_subtype.mpr (M.symm i j (mem_subtype.mp h))
  degree i := by
    rw [card_subtype]
    exact le_trans (Nat.cast_le.mpr (card_filter_le _ _)) (M.degree i)
  distinct i j hj k hk e := Subtype.ext (M.distinct i j (mem_subtype.mp hj) k
    (mem_subtype.mp hk) e)

def independent (T : Finset V) : Prop := ∀ i ∈ T, ∀ j ∈ T, j ∉ M.N i

def rank : ℕ := by
  classical
  exact (univ.filter (independent M)).sup Finset.card

omit [DecidableEq V] in
theorem max_set : ∃ T, independent M T ∧ T.card = rank M := by
  classical
  let F := univ.filter (independent M)
  have h : F.Nonempty := ⟨∅, by simp [F, independent]⟩
  obtain ⟨T,hT,hmax⟩ := exists_max_image F Finset.card h
  exact ⟨T, (mem_filter.mp hT).2, le_antisymm (le_sup (f := Finset.card) hT) (Finset.sup_le hmax)⟩

omit [DecidableEq V] in
theorem rank_bound (T : Finset V) (h : independent M T) : T.card ≤ rank M := by
  classical
  exact le_sup (s := univ.filter (independent M)) (f := Finset.card)
    (mem_filter.mpr ⟨mem_univ T,h⟩)

omit [DecidableEq V] in
theorem rank_pos [Nonempty V] : 1 ≤ rank M := by
  obtain ⟨i⟩ := ‹Nonempty V›
  simpa using rank_bound M {i} (by simpa [independent] using M.simple i)

omit [DecidableEq V] in
theorem rank_le : rank M ≤ Fintype.card V := by
  obtain ⟨T,_,ht⟩ := max_set M
  exact ht ▸ T.card_le_univ

omit [Fintype V] in
theorem lift_set (S : Finset V) :
    ∃ T ⊆ S, independent M T ∧ T.card = rank (induce M S) := by
  obtain ⟨U,hU,hu⟩ := max_set (induce M S)
  refine ⟨U.image Subtype.val, ?_, ?_, (card_image_of_injective _ Subtype.val_injective).trans hu⟩
  · intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact j.property
  · intro i hi j hj
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
    exact fun e => hU x hx y hy (mem_subtype.mpr e)

theorem rank_induce (S : Finset V) : rank (induce M S) ≤ rank M := by
  obtain ⟨T,_,ht,hc⟩ := lift_set M S
  exact hc ▸ rank_bound M T ht

structure Parts {q : ℕ} (S : Fin q → Finset V) : Prop where
  nonempty : ∀ i, (S i).Nonempty
  cover : univ.biUnion S = univ
  disjoint : (↑(univ : Finset (Fin q)) : Set (Fin q)).PairwiseDisjoint S
  separate : ∀ i j, i ≠ j → ∀ a ∈ S i, ∀ b ∈ S j, b ∉ M.N a

variable {M} {q : ℕ} {S : Fin q → Finset V}

theorem Parts.sizes (p : Parts M S) : ∑ i, (S i).card = Fintype.card V := by
  rw [← card_biUnion p.disjoint,p.cover,card_univ]

theorem Parts.ranks (p : Parts M S) :
    ∑ i, rank (induce M (S i)) = rank M := by
  apply le_antisymm
  · choose T hsub hi hc using fun i => lift_set M (S i)
    have hd : (↑(univ : Finset (Fin q)) : Set (Fin q)).PairwiseDisjoint T := by
      intro i hi j hj hij
      exact Disjoint.mono (hsub i) (hsub j) (p.disjoint hi hj hij)
    simp_rw [← hc]
    rw [← card_biUnion hd]
    apply rank_bound
    intro a ha b hb
    obtain ⟨i,_,hai⟩ := mem_biUnion.mp ha
    obtain ⟨j,_,hbj⟩ := mem_biUnion.mp hb
    by_cases he : i = j
    · subst j; exact hi i a hai b hbj
    · exact p.separate i j he a (hsub _ hai) b (hsub _ hbj)
  · obtain ⟨T,ht,hc⟩ := max_set M
    have sub : T ⊆ univ.biUnion (fun i => T.filter (· ∈ S i)) := by
      intro a ha
      have hu : a ∈ univ.biUnion S := by rw [p.cover];exact mem_univ _
      obtain ⟨i,hi,hai⟩ := mem_biUnion.mp hu
      exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨ha,hai⟩⟩
    rw [← hc]
    refine (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum ?_))
    intro i _
    rw [← card_subtype]
    apply rank_bound
    intro a ha b hb h
    exact ht a (mem_subtype.mp ha) b (mem_subtype.mp hb) (mem_subtype.mp h)


theorem density [Nonempty V] (M : Model V A) :
    (Fintype.card V : ℝ) / rank M ≤ Fintype.card A := by
  obtain ⟨S, hs, hcard⟩ := max_set M
  let closed := fun i => insert i (M.N i)
  have cover : univ ⊆ S.biUnion closed := by
    intro x _
    by_contra hx
    have hxs : x ∉ S := fun h =>
      hx (mem_biUnion.mpr ⟨x, h, mem_insert_self _ _⟩)
    have hn : ∀ i ∈ S, x ∉ M.N i := fun i hi hn' =>
      hx (mem_biUnion.mpr ⟨i, hi, mem_insert_of_mem hn'⟩)
    have hi : independent M (insert x S) := by
      intro i hi j hj
      rcases mem_insert.mp hi with hix | his <;> rcases mem_insert.mp hj with hjx | hjs
      · subst i; subst j; exact M.simple _
      · subst i; exact fun h => hn _ hjs (M.symm _ _ h)
      · subst j; exact hn _ his
      · exact hs _ his _ hjs
    have hle := rank_bound M _ hi
    rw [card_insert_of_notMem hxs, hcard] at hle
    exact Nat.not_succ_le_self _ hle
  have hd (i : V) (_ : i ∈ S) : (closed i).card ≤ Fintype.card A := by
    apply (card_insert_le i (M.N i)).trans
    exact_mod_cast (show ((M.N i).card : ℝ) + 1 ≤ Fintype.card A by linarith [M.degree i])
  have h := (card_le_card cover).trans (card_biUnion_le_card_mul S closed (Fintype.card A) hd)
  rw [card_univ,hcard] at h
  rw [div_le_iff₀ (show 0 < (rank M : ℝ) by exact_mod_cast rank_pos M),mul_comm]
  exact_mod_cast h

end Live
