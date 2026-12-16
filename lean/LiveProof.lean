import LivePin

/-!
# Full weighted deletion certificates on mutual choices

The deletion rule tests projection and expected child cost for **every**
competitor. Recursive children use the actual conditional law for each
pinned value. A split is along a partition with no crossing live edges.
Its component laws are obtained by fixing the other components to the
designated assignment, a valid representative in the product case.
We need only domination of the sum of child coefficients on a split.
-/
noncomputable section
namespace Live
open Finset ChoiceLaw EntropyBridge PairProjection Real
variable {A V : Type} [Fintype A] [DecidableEq A] [Fintype V] [DecidableEq V]

def rest (i : V) : Finset V := univ.erase i

/-- The loss is the weighted sum of the actual one-site conditional
divergences. The same data r and C' must work for every competitor. -/
def Cost (x : V → A) (μ : (V → A) → ℝ) (C r : V → ℝ)
    (C' : (i : V) → A → ↥(rest i) → ℝ) : Prop :=
  ∀ ρ, Supported ρ μ → ∑ z, ρ z = 1 →
    (∑ i, r i * ∑ a, marginal (fun z => z i) ρ a *
      loss (restrict (rest i) x) (pin μ (rest i) (Function.update x i a))
        (pin ρ (rest i) (Function.update x i a)) (C' i a)) ≤
      ((∑ i, r i) - 1) * loss x μ ρ C

/-- Fixed terminal size, projection and cost as separate inequalities,
and optional independent splits. All subproofs are finite. -/
inductive Proof {A : Type} [Fintype A] [DecidableEq A] (m : ℝ) :
    ∀ {V : Type} [Fintype V] [DecidableEq V], Model V A →
      (V → A) → ((V → A) → ℝ) → (V → ℝ) → Prop where
  | terminal {V : Type} [Fintype V] [DecidableEq V]
      (M : Model V A) (x : V → A) (μ : (V → A) → ℝ) (C : V → ℝ)
      (small : (Fintype.card V : ℝ) ≤ m) (nonneg : ∀ i, 0 ≤ C i)
      (a : A) (valid : Terminal.Weighted μ a C) : Proof m M x μ C
  | step {V : Type} [Fintype V] [DecidableEq V]
      (M : Model V A) (x : V → A) (μ : (V → A) → ℝ) (C r : V → ℝ)
      (C' : (i : V) → A → ↥(rest i) → ℝ)
      (hr : ∀ i, 0 ≤ r i) (budget : 1 < ∑ i, r i)
      (proj : Projection μ (fun i x => x i) r)
      (cost : Cost x μ C r C')
      (sub : ∀ i, 0 < r i → ∀ a, Proof m (induce M (rest i)) (restrict (rest i) x)
        (pin μ (rest i) (Function.update x i a)) (C' i a)) : Proof m M x μ C
  | split {V : Type} [Fintype V] [DecidableEq V] {q : ℕ}
      (M : Model V A) (x : V → A) (μ : (V → A) → ℝ) (C : V → ℝ)
      (S : Fin q → Finset V) (p : Parts M S) (C' : (j : Fin q) → ↥(S j) → ℝ)
      (dom : ∑ j, ∑ i, C' j i ≤ ∑ i, C i)
      (sub : ∀ j, Proof m (induce M (S j)) (restrict (S j) x)
        (pin μ (S j) x) (C' j)) : Proof m M x μ C

variable [Nonempty A] {M : Model V A} {x : V → A} {C r : V → ℝ}
    {R m : ℝ} {C' : (i : V) → A → ↥(rest i) → ℝ}

theorem Cost.at_abstention (hx : abstains M x) (hR : 1 ≤ R)
    (hA : 1 < (Fintype.card A : ℝ)) (cost : Cost x (M.prob R) C r C') :
    ∑ i, r i * ∑ j, C' i (x i) j ≤ ((∑ i, r i) - 1) * ∑ i, C i := by
  have hsup : Supported (Mixing.point x) (M.prob R) :=
    ⟨by intro z; unfold Mixing.point;split <;> norm_num,
     (M.law _ hR).nonneg,fun z _ => div_pos (exp_pos _) (M.Z_pos R)⟩
  have h := cost _ hsup (by simp [Mixing.point])
  have aux (i : V) : (∑ a, marginal (fun z => z i) (Mixing.point x) a *
      loss (restrict (rest i) x) (pin (M.prob R) (rest i) (Function.update x i a))
        (pin (Mixing.point x) (rest i) (Function.update x i a)) (C' i a)) =
      (∑ j, C' i (x i) j) * log (Fintype.card A) := by
    rw [sum_eq_single (x i)]
    · rw [point_marg, if_pos rfl,one_mul,Function.update_eq_self,
        prob_pin M (rest i) x hx R,point_pin]
      exact loss_equal _ _ (abstain_sub M (rest i) x hx) hR _
    · intro a _ ha
      simp [point_marg,ha]
    · simp
  simp only [aux, loss_equal M x hx hR, ← mul_assoc, ← sum_mul] at h
  exact (mul_le_mul_iff_left₀ (log_pos hA)).mp h

omit [Fintype A] [Nonempty A] [DecidableEq A] in
theorem card_rest (i : V) : (Fintype.card ↥(rest i) : ℝ) = Fintype.card V - (1 : ℝ) := by
  haveI : Nonempty V := ⟨i⟩
  rw [Fintype.card_coe, rest,card_erase_of_mem (mem_univ i),card_univ,
    Nat.cast_sub (Fintype.card_pos (α := V)),Nat.cast_one]


/-- Extract the lower-bound tree. The edge, size, rank and numerical cost
conditions are all consequences, rather than inputs, of the proof rules. -/
theorem reduce {μ : (V → A) → ℝ} (hB : 1001 ≤ (Fintype.card A : ℝ))
    (h : Proof m M x μ C) :
    Nonempty V → abstains M x → μ = M.prob (Mutual.reward (Fintype.card A)) →
    Deletion.Tree (GibbsTest (Fintype.card A)) m (Fintype.card V) (rank M) (∑ i, C i) := by
  have hA' : 1 < (Fintype.card A : ℝ) := by linarith
  have hA : 1 < Fintype.card A := by exact_mod_cast hA'
  have hR := (Mutual.reward_properties hB).1
  induction h with
  | @terminal V _ _ M x μ C small nonneg a valid =>
    intro hn hx he
    subst μ
    refine Deletion.Tree.terminal (by exact_mod_cast Fintype.card_pos (α := V))
      (by exact_mod_cast rank_pos M) small ?_
    simpa using sum_le_sum (s := univ) fun i _ =>
      Terminal.coefficient_unit M hR hA a C nonneg valid i
  | @step V _ _ M x μ C r C' hr budget proj cost _ ih =>
    intro hn hx he
    subst μ
    have hu := UnitProjection.unit M hR hA hr proj
    have hk : 1 < (Fintype.card V : ℝ) := budget.trans_le (by
      simpa using sum_le_sum (s := univ) fun i _ => hu i)
    have ne (i : V) : Nonempty ↥(rest i) := by
      apply Fintype.card_pos_iff.mp
      exact_mod_cast (show (0:ℝ) < Fintype.card ↥(rest i) by rw [card_rest]; linarith)
    let e := (Fintype.equivFin V).symm
    refine Deletion.Tree.deletion (fun i => r (e i))
      (fun i => (rank (induce M (rest (e i))) : ℝ)) (fun i => ∑ j, C' (e i) (x (e i)) j)
      (fun i j => e j ∈ M.N (e i)) rfl hk (by exact_mod_cast rank_pos M)
      (by exact_mod_cast rank_le M) (fun i => hr _) (fun i => hu _) ?_ ?_ ?_ ?_ ?_ ?_
    · intro i j hij
      exact GibbsTest.witnessed (M.law _ hR) (fun i x => x i) r hr proj (e i) (e j) hij
        (M.label _ _) (M.label _ _) (M.X_edge hij) (M.X_edge (M.symm _ _ hij))
    · intro T ht
      have hi : independent M (T.image e) := by
        intro a ha b hb
        obtain ⟨i,h1,rfl⟩ := mem_image.mp ha
        obtain ⟨j,h2,rfl⟩ := mem_image.mp hb
        exact ht i h1 j h2
      have hb := rank_bound M _ hi
      rw [card_image_of_injective _ e.injective] at hb
      exact_mod_cast hb
    · rw [Equiv.sum_comp e r]
      exact budget
    · intro i _
      haveI := ne (e i)
      dsimp only
      exact ⟨by exact_mod_cast rank_pos (induce M (rest (e i))),
        by exact_mod_cast rank_induce M (rest (e i))⟩
    · rw [Equiv.sum_comp e r, Equiv.sum_comp e (fun i => r i * ∑ j, C' i (x i) j)]
      exact cost.at_abstention hx hR hA'
    · intro i hi
      rw [← card_rest (e i)]
      apply ih (e i) hi (x (e i)) (ne _) (abstain_sub M _ x hx)
      rw [Function.update_eq_self]
      exact prob_pin M _ x hx _
  | @split V _ _ q M x μ C S p C' dom _ ih =>
    intro hn hx he
    subst μ
    have ne (j : Fin q) : Nonempty ↥(S j) := by
      obtain ⟨i,hi⟩ := p.nonempty j
      exact ⟨⟨i,hi⟩⟩
    refine Deletion.Tree.split (fun j => (Fintype.card ↥(S j) : ℝ))
      (fun j => (rank (induce M (S j)) : ℝ)) (fun j => ∑ i, C' j i)
      (by exact_mod_cast Fintype.card_pos (α := V)) (by exact_mod_cast rank_pos M)
      ?_ ?_ ?_ ?_ dom ?_
    · intro j
      haveI := ne j
      dsimp only
      exact_mod_cast Fintype.card_pos (α := ↥(S j))
    · intro j
      haveI := ne j
      dsimp only
      exact_mod_cast rank_pos (induce M (S j))
    · simp only [Fintype.card_coe]
      exact_mod_cast p.sizes
    · dsimp only; exact_mod_cast p.ranks
    · exact fun j => ih j (ne j) (abstain_sub M _ x hx) (prob_pin M _ x hx _)

variable [Nonempty V]

theorem lower (hB : 1001 ≤ (Fintype.card A : ℝ)) (hm : 1 ≤ m) (hx : abstains M x)
    (h : Proof m M x (M.prob (Mutual.reward (Fintype.card A))) C) :
    ((Fintype.card V : ℝ) / rank M) ^ (1/5 : ℝ) / (3 * Real.exp (11/10) * m) ≤
      (∑ i, C i) / Fintype.card V :=
  gibbs_lower hB hm (by exact_mod_cast Fintype.card_pos (α := V))
    (by exact_mod_cast rank_pos M) (density M) (reduce hB h ‹Nonempty V› hx rfl)

theorem some_large (hB : 1001 ≤ (Fintype.card A : ℝ)) (hm : 1 ≤ m) (hx : abstains M x)
    (h : Proof m M x (M.prob (Mutual.reward (Fintype.card A))) C) :
    ∃ i, ((Fintype.card V : ℝ) / rank M) ^ (1/5 : ℝ) / (3 * Real.exp (11/10) * m) ≤ C i := by
  obtain ⟨i,_,hi⟩ := exists_max_image univ C univ_nonempty
  refine ⟨i,(lower hB hm hx h).trans ?_⟩
  rw [div_le_iff₀ (show 0 < (Fintype.card V : ℝ) by exact_mod_cast Fintype.card_pos),mul_comm]
  simpa using sum_le_sum (s := univ) hi

end Live
