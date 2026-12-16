import Reduction

/-! # The variance estimate after arbitrary feasible pinnings

Keep the same finite space of vertices. Pinning a site reduces its list to
one colour and sets every incident agreement factor to one. The original
factors are transferred to its neighbours. This preserves the unnormalised
mass on the pinning event, even when several pinned vertices are adjacent.
-/
open Finset
open scoped Classical
noncomputable section
namespace WeightedPotts

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
  [DecidableRel G.Adj] (A : V → Finset ℕ) (β : Sym2 V → ℝ) (w : V → ℕ → ℝ)
  (i : V) (a : ℕ)

def reset (e : Sym2 V) := if i ∈ e then (1 : ℝ) else β e

def update (j : V) (b : ℕ) : ℝ :=
  w j b * (if G.Adj i j ∧ b = a then β s(i,j) else 1)

def allowed (j : V) : Finset ℕ :=
  if j = i then {a} else (A j).filter fun b => 0 < update G β w i a j b

lemma degree_reset (j : V) (hne : j ≠ i) :
    degree G (reset β i) j =
      degree G β j - (if G.Adj i j then 1 - β s(i,j) else 0) := by
  rw [degree_eq, degree_eq]
  have hs : ∀ k, (if G.Adj j k then 1 - reset β i s(j,k) else 0) =
      (if G.Adj j k then 1 - β s(j,k) else 0) -
      (if k = i then (if G.Adj i j then 1 - β s(i,j) else 0) else 0) := by
    intro k
    by_cases h : k = i
    · subst k
      by_cases hh : G.Adj i j
      · simp [reset, hh, hh.symm, Sym2.eq_swap (a := j) (b := i)]
      · simp [hh, show ¬G.Adj j i from fun t => hh t.symm]
    · simp [reset, Sym2.mem_iff, Ne.symm hne, Ne.symm h, h]
  simp_rw [hs, sum_sub_distrib]
  simp

lemma reset_self : degree G (reset β i) i = 0 := by
  rw [degree_eq]
  simp [reset]

variable {G A β w} {κ : ℝ} {q : ℕ}

lemma Data.update_bounds (d : Data G A β w κ q) (j : V) (b : ℕ) (hb : b ∈ A j) :
    0 ≤ update G β w i a j b ∧ update G β w i a j b ≤ w j b := by
  have hp := (d.activities j b hb).1.le
  unfold update
  split_ifs with h
  · exact ⟨mul_nonneg hp (d.edges _ _ h.1).1,
      mul_le_of_le_one_right hp (d.edges _ _ h.1).2⟩
  · simpa using hp

lemma Data.change_total (d : Data G A β w κ q) (j : V) (hne : j ≠ i) :
    let W := total A w j
    let W' := total (allowed G A β w i a) (update G β w i a) j
    W' ≤ W ∧ W - W' ≤ if G.Adj i j then 1 - β s(i,j) else 0 := by
  simp only [total, allowed, if_neg hne]
  have he : (∑ b ∈ (A j).filter (fun b => 0 < update G β w i a j b),
       update G β w i a j b) = ∑ b ∈ A j, update G β w i a j b := by
    refine sum_subset (filter_subset _ _) ?_
    intro b hb hn
    exact le_antisymm (not_lt.mp fun hp => hn (mem_filter.mpr ⟨hb,hp⟩))
      (d.update_bounds i a j b hb).1
  rw [he]
  refine ⟨sum_le_sum fun b hb => (d.update_bounds i a j b hb).2, ?_⟩
  rw [← sum_sub_distrib]
  by_cases hj : G.Adj i j
  · rw [if_pos hj]
    have hp := sub_nonneg.mpr (d.edges _ _ hj).2
    by_cases h : a ∈ A j
    · rw [sum_eq_single_of_mem a h]
      · simp only [update, hj, and_self, if_true]
        nlinarith [mul_nonneg (sub_nonneg.mpr (d.activities j a h).2) hp]
      · intro b _ hne'
        simp [update, hne']
    · rw [sum_eq_zero]
      · exact hp
      · intro b hb
        simp [update, ne_of_mem_of_not_mem hb h]
  · simp [update, hj]

lemma Data.pin (d : Data G A β w κ q) (hk : κ ≤ 1) (ha : a ∈ A i) :
    Data G (allowed G A β w i a) (reset β i) (update G β w i a) κ q := by
  have sub (j : V) : allowed G A β w i a j ⊆ A j := by
    by_cases h : j = i
    · subst j
      simpa [allowed] using ha
    · simp only [allowed, if_neg h]
      exact filter_subset _ _
  have hb (j k) (he : G.Adj j k) : 0 ≤ reset β i s(j,k) ∧ reset β i s(j,k) ≤ 1 := by
    unfold reset
    split
    · exact ⟨zero_le_one, le_rfl⟩
    · exact d.edges _ _ he
  have hself : total (allowed G A β w i a) (update G β w i a) i = w i a := by
    simp [total, allowed, update]
  have hs (j : V) (hne : j ≠ i) :
      total A w j - degree G β j ≤
        total (allowed G A β w i a) (update G β w i a) j - degree G (reset β i) j := by
    rw [degree_reset G β i j hne]
    linarith [(d.change_total i a j hne).2]
  refine ⟨fun j => (sub j).trans (d.palette j), hb, ?_, d.rate, ?_, ?_⟩
  · intro j b h
    refine ⟨?_, (d.update_bounds i a j b (sub j h)).2.trans (d.activities _ _ (sub j h)).2⟩
    by_cases hj : j = i
    · subst j
      simpa [update] using (d.activities _ _ (sub i h)).1
    · simp only [allowed, if_neg hj] at h
      exact (mem_filter.mp h).2
  · intro j
    by_cases hj : j = i
    · subst j
      rw [hself]
      exact (d.activities i _ ha).1
    have hn : 0 ≤ degree G (reset β i) j := by
      rw [degree_eq]
      refine sum_nonneg fun k _ => ?_
      split_ifs with h
      · exact sub_nonneg.mpr (hb j k h).2
      · exact le_rfl
    linarith [hs j hj, d.spare j, mul_pos d.rate (d.positive j)]
  · intro j
    by_cases hj : j = i
    · subst j
      rw [reset_self, sub_zero, hself]
      exact mul_le_of_le_one_left (d.activities i _ ha).1.le hk
    exact (mul_le_mul_of_nonneg_left (d.change_total i a j hj).1 d.rate.le).trans
      ((d.spare j).trans (hs j hj))

open Potts
lemma pin_mass (x : V → ℕ) (hx : x i = a) :
    mass G (reset β i) (update G β w i a) x = mass G β w x := by
  have hp : (∏ j, if G.Adj i j ∧ x j = a then β s(i,j) else 1) =
      ∏ e ∈ mono G x, if i ∈ e then β e else 1 := by
    rw [← prod_filter, ← prod_filter]
    refine prod_bij (fun j _ => s(i,j)) ?_ ?_ ?_ (by intros; rfl)
    · intro j hj
      obtain ⟨h,hj'⟩ := (mem_filter.mp hj).2
      exact mem_filter.mpr ⟨(mem_mono _ _ _ _).mpr ⟨h,hx.trans hj'.symm⟩,
        Sym2.mem_iff.mpr (Or.inl rfl)⟩
    · intro j _ k _ he
      exact (Sym2.mkEmbedding i).injective he
    · intro e
      induction e using Sym2.inductionOn with
      | _ j k =>
        rw [mem_filter, mem_mono, Sym2.mem_iff]
        rintro ⟨⟨h,h'⟩,rfl|rfl⟩
        · exact ⟨k, mem_filter.mpr ⟨mem_univ _,h,h'.symm.trans hx⟩, rfl⟩
        · exact ⟨j, mem_filter.mpr ⟨mem_univ _,h.symm,h'.trans hx⟩, Sym2.eq_swap⟩
  unfold mass update
  rw [prod_mul_distrib, hp, mul_assoc, ← prod_mul_distrib]
  congr 1
  apply prod_congr rfl
  intro e _
  by_cases h : i ∈ e <;> simp [reset,h]

lemma Data.pin_support (d : Data G A β w κ q) (ha : a ∈ A i) :
    support G (allowed G A β w i a) (reset β i) (update G β w i a) =
    (support G A β w).filter fun x => x i = a := by
  ext x
  simp only [support, mem_filter, Fintype.mem_piFinset]
  constructor
  · rintro ⟨h,hp⟩
    have he : x i = a := by simpa [allowed] using h i
    rw [pin_mass i a x he] at hp
    refine ⟨⟨?_,hp⟩,he⟩
    intro j
    by_cases hj : j = i
    · subst j
      rwa [he]
    · have hh := h j
      simp only [allowed, if_neg hj] at hh
      exact (mem_filter.mp hh).1
  · rintro ⟨⟨h,hp⟩,he⟩
    rw [← pin_mass (G := G) (β := β) (w := w) i a x he] at hp
    refine ⟨?_,hp⟩
    intro j
    by_cases hj : j = i
    · subst j
      simp [allowed,he]
    · simp only [allowed, if_neg hj, mem_filter]
      refine ⟨h j, lt_of_le_of_ne (d.update_bounds i a j (x j) (h j)).1 ?_⟩
      intro hz
      have hn : (∏ k, update G β w i a k (x k)) = 0 := prod_eq_zero (mem_univ j) hz.symm
      unfold mass at hp
      rw [hn, zero_mul] at hp
      exact (lt_irrefl _ hp)

variable (G A β w)
def fiber (S : Finset V) (z : V → ℕ) : Finset (V → ℕ) :=
  (support G A β w).filter fun x => ∀ j ∈ S, x j = z j

def conditionalMean (S : Finset V) (z : V → ℕ) (f : (V → ℕ) → ℝ) : ℝ :=
  (∑ x ∈ fiber G A β w S z, mass G β w x * f x) / ∑ x ∈ fiber G A β w S z, mass G β w x

def conditionalVar (S : Finset V) (z : V → ℕ) (f : (V → ℕ) → ℝ) : ℝ :=
  conditionalMean G A β w S z (fun x => (f x - conditionalMean G A β w S z f)^2)

variable {G A β w}

theorem Data.restrict (d : Data G A β w κ q) (hk : κ ≤ 1) (S : Finset V) (z : V → ℕ)
    (hne : (fiber G A β w S z).Nonempty) :
    ∃ (B : V → Finset ℕ) (b : Sym2 V → ℝ) (v : V → ℕ → ℝ),
      Data G B b v κ q ∧ support G B b v = fiber G A β w S z ∧
        ∀ x ∈ fiber G A β w S z, mass G b v x = mass G β w x := by
  induction S using Finset.induction_on with
  | empty => exact ⟨A,β,w,d,by simp [fiber],fun _ _ => rfl⟩
  | @insert j S _ ih =>
    have hstep (x) : x ∈ fiber G A β w (insert j S) z ↔
        x ∈ fiber G A β w S z ∧ x j = z j := by
      simp [fiber, and_left_comm, and_comm]
    obtain ⟨y,hy⟩ := hne
    obtain ⟨hy',he⟩ := (hstep y).mp hy
    obtain ⟨B,b,v,d',ht,hm⟩ := ih ⟨y,hy'⟩
    have hj : z j ∈ B j := by
      rw [← he]
      rw [← ht] at hy'
      exact Fintype.mem_piFinset.mp (mem_filter.mp hy').1 j
    refine ⟨_,_,_, d'.pin j (z j) hk hj, ?_, ?_⟩
    · rw [d'.pin_support j (z j) hj,ht]
      exact Finset.ext fun x => mem_filter.trans (hstep x).symm
    · intro x hx
      obtain ⟨hx',he'⟩ := (hstep x).mp hx
      exact (pin_mass j (z j) x he').trans (hm x hx')

/-- Section 6 spectral independence on every feasible pinning, using the
original weighted mass restricted to the event X|P = z|P. The bound uses
only the slack of the original instance. For a sum over free sites only,
take zero observables at pinned sites. -/
theorem pinned_variance (ha : ∀ i, A i ⊆ range q)
    (hb : ∀ i j, G.Adj i j → 0 ≤ β s(i,j) ∧ β s(i,j) ≤ 1)
    (hw : ∀ i, ∀ a ∈ A i, 0 < w i a ∧ w i a ≤ 1)
    {δ S : ℝ} (hd : 0 < δ) (hs : 0 < S)
    (hw' : ∀ i, degree G β i + S ≤ total A w i)
    (hs' : ∀ i, δ * degree G β i ≤ S)
    (P : Finset V) (z : V → ℕ) (hne : (fiber G A β w P z).Nonempty) (u : V → ℕ → ℝ) :
    conditionalVar G A β w P z (fun x => ∑ i, u i (x i)) ≤
      (1 / min (1/2) (δ/(1+δ))) *
        ∑ i, conditionalVar G A β w P z (fun x => u i (x i)) := by
  have d := from_slack ha hb hw hd hs hw' hs'
  obtain ⟨B,b,v,d',ht,hm⟩ := d.restrict ((min_le_left _ _).trans (by norm_num)) P z hne
  have he (f : (V → ℕ) → ℝ) : conditionalMean G A β w P z f = mean G B b v f := by
    unfold conditionalMean mean
    rw [ht]
    exact congrArg₂ (· / ·)
      (sum_congr rfl fun x hx => congrArg (· * f x) (hm x hx).symm)
      (sum_congr rfl fun x hx => (hm x hx).symm)
  simp only [conditionalVar, he]
  exact d'.spectral u

end WeightedPotts

#print axioms WeightedPotts.pinned_variance
