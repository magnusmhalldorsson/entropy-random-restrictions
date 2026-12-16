import Check

/-! # Weighted lists as an edge-only model with forced leaves

The input graph, lists, weights and edge factors are those of the current
instance, including any already absorbed pinnings. Colours use a common
natural-number encoding. No lower bound on a positive activity is required.
-/
open Finset ColoringFiveQuarters Potts Potts.Sampling Optimal.Field
open scoped Classical
noncomputable section
namespace WeightedPotts
variable {V : Type} [Fintype V] [DecidableEq V]

abbrev Leaf (A : V → Finset ℕ) := Σ i, ↥(A i)
abbrev Node (A : V → Finset ℕ) := V ⊕ Leaf A

variable (G : SimpleGraph V) [DecidableRel G.Adj] (A : V → Finset ℕ)
  (β : Sym2 V → ℝ) (w : V → ℕ → ℝ)

def adj : Node A → Node A → Prop
  | .inl i, .inl j => G.Adj i j
  | .inl i, .inr l => i = l.1
  | .inr l, .inl i => i = l.1
  | .inr _, .inr _ => False

def graph : SimpleGraph (Node A) where
  Adj := adj G A
  symm := by
    constructor
    rintro (i|i) (j|j) h <;> simp only [adj] at * <;> first | exact h | exact h.symm
  loopless := by constructor; rintro (i|i) <;> simp [adj]

def factor : Node A → Node A → ℝ
  | .inl i, .inl j => β s(i,j)
  | .inl _, .inr l | .inr l, .inl _ => w l.1 l.2
  | .inr _, .inr _ => 1

def edge : Sym2 (Node A) → ℝ :=
  Sym2.lift ⟨factor A β w, by
    rintro (i|i) (j|j) <;> simp only [factor]; rw [Sym2.eq_swap]⟩

def lists : Node A → Finset ℕ := Sum.elim A (fun l => {l.2.val})
def extend (x : V → ℕ) : Node A → ℕ := Sum.elim x (fun l => l.2.val)
def obs (u : V → ℕ → ℝ) : Node A → ℕ → ℝ := Sum.elim u (fun _ => 0)
def total (i : V) : ℝ := ∑ a ∈ A i, w i a
def degree (i : V) : ℝ := ∑ e ∈ G.incidenceFinset i, (1 - β e)
def aux (κ : ℝ) : Node A → ℝ := Sum.elim (fun i => κ * total A w i) (fun l => w l.1 l.2)
def rate (κ : ℝ) : Node A → ℝ := Sum.elim (fun _ => κ) (fun _ => 1)

/-- Original vertex activities times the factors of monochromatic edges. -/
def mass (x : V → ℕ) : ℝ := (∏ i, w i (x i)) * ∏ e ∈ mono G x, β e

def support : Finset (V → ℕ) :=
  (Fintype.piFinset A).filter fun x => 0 < mass G β w x

lemma degree_eq (i : V) : degree G β i =
    ∑ j, if G.Adj i j then 1 - β s(i,j) else 0 := by
  rw [← sum_filter]
  symm
  refine sum_bij (fun j _ => s(i,j)) ?_ ?_ ?_ (by intros; rfl)
  · intro j hj
    exact (G.mem_incidenceFinset _ _).mpr ((G.mem_incidenceSet _ _).mpr (mem_filter.mp hj).2)
  · intro j _ k _ he
    exact (Sym2.mkEmbedding i).injective he
  · intro e
    induction e using Sym2.inductionOn with
    | _ j k =>
      rw [G.mem_incidenceFinset, SimpleGraph.mk'_mem_incidenceSet_iff]
      rintro ⟨h,rfl|rfl⟩
      · exact ⟨k, mem_filter.mpr ⟨mem_univ _, h⟩, rfl⟩
      · exact ⟨j, mem_filter.mpr ⟨mem_univ _, h.symm⟩, Sym2.eq_swap⟩

lemma spare_left (i : V) :
    effSpare (graph G A) (edge A β w) (lists A) (.inl i) =
      total A w i - degree G β i := by
  change ((A i).card : ℝ) - degree (graph G A) (edge A β w) (.inl i) = _
  rw [degree_eq, Fintype.sum_sum_type, Fintype.sum_sigma, degree_eq]
  let f := fun v : Node A => if (graph G A).Adj (.inl i) v then
    1 - edge A β w s(Sum.inl i,v) else 0
  have h₁ : (∑ j, f (.inl j)) = ∑ j, if G.Adj i j then 1 - β s(i,j) else 0 := by
    apply sum_congr rfl
    intro j _
    by_cases h : G.Adj i j
    · rw [if_pos h]; exact if_pos h
    · rw [if_neg h]; exact if_neg h
  have h₂ : (∑ j, ∑ a : ↥(A j), f (.inr ⟨j,a⟩)) = ∑ a : ↥(A i), (1 - w i a) := by
    rw [sum_eq_single i]
    · exact sum_congr rfl fun _ _ => if_pos (show i = i from rfl)
    · intro j _ hj
      exact sum_eq_zero fun _ _ => if_neg (Ne.symm hj)
    · simp
  change ((A i).card : ℝ) - ((∑ j, f (.inl j)) + ∑ j, ∑ a : ↥(A j), f (.inr ⟨j,a⟩)) = _
  rw [h₁,h₂]
  have he : (∑ a : ↥(A i), w i a) = total A w i :=
    (Finset.sum_subtype (A i) (fun _ => Iff.rfl) (w i)).symm
  rw [sum_sub_distrib, he]
  simp
  ring

omit [DecidableRel G.Adj] in
lemma spare_right (l : Leaf A) :
    effSpare (graph G A) (edge A β w) (lists A) (.inr l) = w l.1 l.2 := by
  change (({l.2.val} : Finset ℕ).card : ℝ) - degree (graph G A) (edge A β w) (.inr l) = _
  rw [degree_eq, Fintype.sum_sum_type]
  rw [sum_eq_single l.1]
  · simp [graph, adj, edge, factor]
  · intro i _ hi
    exact if_neg hi
  · simp

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma leaf_condition (κ : ℝ) (hk : 0 < κ) (hw : ∀ i, ∀ a ∈ A i, 0 < w i a)
    (u : V → ℕ → ℝ) :
    HasLeaves (graph G A) (edge A β w) (lists A) (aux A w κ) (rate A κ) (obs A u) := by
  rintro (i|l)
  · right
    refine ⟨w i, hk, rfl, hw i, ?_⟩
    intro a ha
    exact ⟨.inr ⟨i, a, ha⟩, rfl, rfl, rfl⟩
  · exact Or.inl rfl

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma edge_bounds (hb : ∀ i j, G.Adj i j → 0 ≤ β s(i,j) ∧ β s(i,j) ≤ 1)
    (hw : ∀ i, ∀ a ∈ A i, 0 < w i a ∧ w i a ≤ 1)
    (e : Sym2 (Node A)) (he : (graph G A).edgeSet e) :
    0 ≤ edge A β w e ∧ edge A β w e ≤ 1 := by
  induction e using Sym2.inductionOn with
  | _ i j =>
    rw [show (graph G A).edgeSet s(i,j) ↔ _ from (graph G A).mem_edgeSet] at he
    cases i <;> cases j
    · exact hb _ _ he
    · rename_i _ l
      exact ⟨(hw _ _ l.2.property).1.le,(hw _ _ l.2.property).2⟩
    · rename_i l _
      exact ⟨(hw _ _ l.2.property).1.le,(hw _ _ l.2.property).2⟩
    · exact False.elim he

omit [DecidableEq V] in
lemma mem_mono (x : V → ℕ) (i j : V) :
    s(i,j) ∈ mono G x ↔ G.Adj i j ∧ x i = x j := by
  simp [mono]

def old : Sym2 V → Sym2 (Node A) := Sym2.map Sum.inl

def chosen (x : V → ℕ) (hx : ∀ i, x i ∈ A i) (i : V) : Sym2 (Node A) :=
  s(Sum.inl i, Sum.inr ⟨i,x i,hx i⟩)

lemma mono_split (x : V → ℕ) (hx : ∀ i, x i ∈ A i) :
    mono (graph G A) (extend A x) =
      (mono G x).image (old A) ∪ univ.image (chosen A x hx) := by
  ext e
  induction e using Sym2.inductionOn with
  | _ i j =>
    rw [mem_mono,mem_union,mem_image,mem_image,Sym2.exists]
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        simp only [old, Sym2.map_mk, chosen, Sym2.eq_iff, Sum.inl.injEq, reduceCtorEq,
          and_false, or_false, exists_false]
        change G.Adj i j ∧ x i = x j ↔ _
        constructor
        · exact fun h => ⟨i,j,(mem_mono _ _ _ _).mpr h, Or.inl ⟨rfl,rfl⟩⟩
        · rintro ⟨u,v,h,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
          · exact (mem_mono _ _ _ _).mp h
          · rw [Sym2.eq_swap] at h
            exact (mem_mono _ _ _ _).mp h
      | inr l =>
        rcases l with ⟨j,a,ha⟩
        simp [old, chosen, graph, adj, extend, Sigma.mk.injEq]
        rintro rfl
        simp [eq_comm]
    | inr l =>
      cases j with
      | inl i =>
        rcases l with ⟨j,a,ha⟩
        simp [old, chosen, graph, adj, extend, Sigma.mk.injEq]
        rintro rfl
        simp [eq_comm]
      | inr l' =>
        simp [old, chosen, graph, adj]

lemma product_eq (x : V → ℕ) (hx : ∀ i, x i ∈ A i) :
    ∏ e ∈ mono (graph G A) (extend A x), edge A β w e = mass G β w x := by
  have hd : Disjoint ((mono G x).image (old A)) (univ.image (chosen A x hx)) := by
    rw [disjoint_left]
    intro e he hf
    obtain ⟨z,_,rfl⟩ := mem_image.mp he
    obtain ⟨i,_,hi⟩ := mem_image.mp hf
    induction z using Sym2.inductionOn with
    | _ a b => simp [old, chosen] at hi
  have hi : Function.Injective (chosen A x hx) := by
    intro i j h
    simp [chosen] at h
    exact h.1
  rw [mono_split G A x hx, prod_union hd, prod_image (show Function.Injective (old A) from Sym2.map.injective Sum.inl_injective).injOn,
      prod_image hi.injOn, mul_comm]
  unfold mass
  congr 1
  · apply prod_congr rfl
    intro e _
    induction e using Sym2.inductionOn
    rfl

variable {q : ℕ}

omit [Fintype V] [DecidableEq V] in
lemma palette (ha : ∀ i, A i ⊆ range q) : ∀ v, lists A v ⊆ range q := by
  rintro (i|l)
  · exact ha i
  · exact singleton_subset_iff.mpr (ha l.1 l.2.property)

omit [Fintype V] [DecidableEq V] in
lemma listed (x : V → ℕ) (hx : ∀ i, x i ∈ A i) :
    ∀ v, extend A x v ∈ lists A v := by
  rintro (i|l)
  · exact hx i
  · exact mem_singleton_self _

lemma valid (_ha : ∀ i, A i ⊆ range q) (x : V → ℕ) (hx : ∀ i, x i ∈ A i) :
    extend A x ∈ states (lists A) q := by
  exact Fintype.mem_piFinset.mpr fun v => mem_insert_of_mem (listed A x hx v)

lemma weight_eq (ha : ∀ i, A i ⊆ range q) (x : V → ℕ) (hx : ∀ i, x i ∈ A i) :
    weight (graph G A) (edge A β w) 0 (lists A) q (extend A x) = mass G β w x := by
  rw [weight_eq_potts _ _ _ _ _ (palette A ha), FlagAvg.potts_of_mem _ _ _ _ _ (valid A ha x hx)]
  have hz : blanks q (extend A x) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro v hv
    have h := mem_range.mp (palette A ha v (listed A x hx v))
    rw [(mem_filter.mp hv).2, blank] at h
    omega
  rw [hz, prod_empty, one_mul, product_eq G A β w x hx]

/-- All assumptions concern the original weighted instance. -/
structure Data (κ : ℝ) (q : ℕ) : Prop where
  palette : ∀ i, A i ⊆ range q
  edges : ∀ i j, G.Adj i j → 0 ≤ β s(i,j) ∧ β s(i,j) ≤ 1
  activities : ∀ i, ∀ a ∈ A i, 0 < w i a ∧ w i a ≤ 1
  rate : 0 < κ
  positive : ∀ i, 0 < total A w i
  spare : ∀ i, κ * total A w i ≤ total A w i - degree G β i

abbrev augSupport (q : ℕ) := supp (graph G A) (edge A β w) 0 (lists A) q
abbrev augMass (q : ℕ) := weight (graph G A) (edge A β w) 0 (lists A) q

variable {G A β w} {κ : ℝ}

lemma Data.bounds (d : Data G A β w κ q) :
    ∀ e ∈ (graph G A).edgeFinset, 0 ≤ edge A β w e ∧ edge A β w e ≤ 1 :=
  fun e he => edge_bounds G A β w d.edges d.activities e (SimpleGraph.mem_edgeFinset.mp he)

/-- Extension is a weight-preserving bijection of positive supports.
The reverse inclusion rules out private blank symbols at activity zero. -/
theorem Data.support_eq (d : Data G A β w κ q) :
    augSupport G A β w q = (support G A β w).image (extend A) := by
  ext y
  constructor
  · intro hy
    have hp := (mem_filter.mp hy).2
    unfold augSupport at hy
    rw [supp_eq_zeroEdges (WeightedPotts.palette A d.palette) d.bounds] at hy
    have h := (mem_Ω_iff'.mp hy).1
    let x := fun i => y (.inl i)
    have hx : ∀ i, x i ∈ A i := fun i => h (.inl i)
    have he : extend A x = y := by
      funext v
      cases v with
      | inl i => rfl
      | inr l => exact (mem_singleton.mp (h (.inr l))).symm
    refine mem_image.mpr ⟨x, mem_filter.mpr ⟨Fintype.mem_piFinset.mpr hx, ?_⟩,he⟩
    rw [← weight_eq G A β w d.palette x hx, he]
    exact hp
  · intro h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    obtain ⟨hl,hp⟩ := mem_filter.mp hx
    have hx' := Fintype.mem_piFinset.mp hl
    refine mem_filter.mpr ⟨valid A d.palette x hx', ?_⟩
    rw [weight_eq G A β w d.palette x hx']
    exact hp

theorem Data.transfer (d : Data G A β w κ q) (F : (Node A → ℕ) → ℝ) :
    (∑ y ∈ augSupport G A β w q, augMass G A β w q y * F y) =
    ∑ x ∈ support G A β w, mass G β w x * F (extend A x) := by
  have hi : Function.Injective (extend A) := by
    intro x z h
    exact funext fun i => congrFun h (.inl i)
  rw [d.support_eq, sum_image hi.injOn]
  apply sum_congr rfl
  intro x hx
  rw [augMass, weight_eq G A β w d.palette x (Fintype.mem_piFinset.mp (mem_filter.mp hx).1)]

theorem Data.partition (d : Data G A β w κ q) :
    (∑ y ∈ augSupport G A β w q, augMass G A β w q y) =
    ∑ x ∈ support G A β w, mass G β w x := by
  simpa only [mul_one] using d.transfer (fun _ => 1)

omit [DecidableEq V] in
lemma obs_sum (A : V → Finset ℕ) (x : V → ℕ) (u : V → ℕ → ℝ) :
    (∑ v, obs A u v (extend A x v)) = ∑ i, u i (x i) := by
  simp [Fintype.sum_sum_type, obs, extend]

omit [DecidableEq V] in
lemma obs_sq (A : V → Finset ℕ) (x : V → ℕ) (u : V → ℕ → ℝ) :
    (∑ v, (obs A u v (extend A x v))^2) = ∑ i, (u i (x i))^2 := by
  simp [Fintype.sum_sum_type, obs, extend]

theorem Data.centered (d : Data G A β w κ q) (u : V → ℕ → ℝ)
    (hz : 0 < ∑ x ∈ support G A β w, mass G β w x)
    (hm : (∑ x ∈ support G A β w, mass G β w x * ∑ i, u i (x i)) = 0) :
    (∑ x ∈ support G A β w, mass G β w x * (∑ i, u i (x i))^2) /
       (∑ x ∈ support G A β w, mass G β w x) ≤
    (1 / κ) * ((∑ x ∈ support G A β w, mass G β w x * ∑ i, (u i (x i))^2) /
       (∑ x ∈ support G A β w, mass G β w x)) := by
  have hp : ∀ v, 0 < aux A w κ v := by
    rintro (i|l)
    · exact mul_pos d.rate (d.positive i)
    · exact (d.activities _ _ l.2.property).1
  have hs : ∀ v, aux A w κ v ≤ effSpare (graph G A) (edge A β w) (lists A) v := by
    rintro (i|l)
    · rw [spare_left]
      exact d.spare i
    · rw [spare_right]
      exact le_rfl
  have hl := leaf_condition G A β w κ d.rate (fun i a h => (d.activities i a h).1) u
  have hr : ∀ v, obs A u v = 0 ∨ WeightedPotts.rate A κ v = κ := by
    rintro (i|l)
    · exact Or.inr rfl
    · exact Or.inl rfl
  have h := ProjectionCheck.centered (WeightedPotts.palette A d.palette) d.bounds hp hs hl hr
  dsimp only at h
  have ht := d.transfer (fun y => ∑ v, obs A u v (y v))
  have ht₂ := d.transfer (fun y => (∑ v, obs A u v (y v))^2)
  have ht₃ := d.transfer (fun y => ∑ v, (obs A u v (y v))^2)
  simp only [obs_sum, obs_sq, augSupport, augMass] at ht ht₂ ht₃
  have he := d.partition
  unfold augSupport augMass at he
  rw [ht, ht₂, ht₃, he] at h
  exact h hz hm

/-- Greedy list colouring needs only one more colour than the hard degree. -/
lemma greedy (h : ∀ i, G.degree i < (A i).card) : (Ω G A).Nonempty := by
  have aux' (S : Finset V) : ∃ x : V → ℕ, (∀ i ∈ S, x i ∈ A i) ∧
      (∀ i ∈ S, ∀ j ∈ S, G.Adj i j → x i ≠ x j) := by
    induction S using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert i S hi ih =>
      obtain ⟨x,hx,hh⟩ := ih
      have hc : ((G.neighborFinset i).image x).card < (A i).card :=
        lt_of_le_of_lt card_image_le (by simpa using h i)
      obtain ⟨a,ha,hout⟩ := exists_mem_notMem_of_card_lt_card hc
      have hn (j) (he : G.Adj i j) : a ≠ x j := by
        intro heq
        exact hout (mem_image.mpr ⟨j, (G.mem_neighborFinset i j).mpr he, heq.symm⟩)
      refine ⟨Function.update x i a, ?_, ?_⟩
      · intro j hj
        rcases mem_insert.mp hj with rfl|hj'
        · simpa using ha
        · rw [Function.update_of_ne (ne_of_mem_of_not_mem hj' hi)]
          exact hx _ hj'
      · intro j hj k hk he
        rcases mem_insert.mp hj with rfl|hj' <;> rcases mem_insert.mp hk with rfl|hk'
        · exact (he.ne rfl).elim
        · rw [Function.update_self, Function.update_of_ne he.ne.symm]
          exact hn _ he
        · rw [Function.update_self, Function.update_of_ne he.ne]
          exact (hn _ he.symm).symm
        · rw [Function.update_of_ne (ne_of_mem_of_not_mem hj' hi),
              Function.update_of_ne (ne_of_mem_of_not_mem hk' hi)]
          exact hh _ hj' _ hk' he
  obtain ⟨x,hx,hh⟩ := aux' univ
  exact ⟨x,mem_Ω_iff'.mpr ⟨fun i => hx i (mem_univ _),
    fun i j => hh i (mem_univ _) j (mem_univ _)⟩⟩

lemma exists_supported (ha : ∀ i, A i ⊆ range q)
    (hb : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1)
    (hs : ∀ i, 0 < effSpare G β A i) : (supp G β 0 A q).Nonempty := by
  rw [supp_eq_zeroEdges ha hb]
  apply greedy
  intro i
  have ht : ((hard (G.edgeFinset.filter (fun e => β e = 0))).degree i : ℝ) < (A i).card := by
    rw [FlagAvg.degree_hard G (filter_subset _ _)]
    refine lt_of_le_of_lt (sum_le_sum ?_) (sub_pos.mp (hs i))
    intro e he
    split_ifs with h
    · rw [(mem_filter.mp h).2, sub_zero]
    · exact sub_nonneg.mpr (hb e (SimpleGraph.mem_edgeFinset.mpr
        ((G.mem_incidenceFinset i e).mp he).1)).2
  exact_mod_cast ht

theorem Data.partition_pos (d : Data G A β w κ q) :
    0 < ∑ x ∈ support G A β w, mass G β w x := by
  rw [← d.partition]
  refine sum_pos (fun y hy => (mem_filter.mp hy).2) (exists_supported
    (WeightedPotts.palette A d.palette) d.bounds ?_)
  rintro (i|l)
  · rw [spare_left]
    exact lt_of_lt_of_le (mul_pos d.rate (d.positive i)) (d.spare i)
  · rw [spare_right]
    exact (d.activities _ _ l.2.property).1

variable (G A β w)

/-- Expectation and variance for the original, unaugmented weighted law. -/
def mean (f : (V → ℕ) → ℝ) : ℝ :=
  (∑ x ∈ support G A β w, mass G β w x * f x) / ∑ x ∈ support G A β w, mass G β w x

def variance (f : (V → ℕ) → ℝ) : ℝ :=
  mean G A β w (fun x => (f x - mean G A β w f)^2)

lemma mean_sum (f : V → (V → ℕ) → ℝ) :
    mean G A β w (fun x => ∑ i, f i x) = ∑ i, mean G A β w (f i) := by
  unfold mean
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_div]

variable {G A β w}

theorem Data.spectral (d : Data G A β w κ q) (u : V → ℕ → ℝ) :
    variance G A β w (fun x => ∑ i, u i (x i)) ≤
      (1 / κ) * ∑ i, variance G A β w (fun x => u i (x i)) := by
  let m := fun i => mean G A β w (fun x => u i (x i))
  let c := fun i a => u i a - m i
  have hh (x : V → ℕ) : (∑ i, c i (x i)) =
      (∑ i, u i (x i)) - mean G A β w (fun z => ∑ i, u i (z i)) := by
    rw [mean_sum G A β w (fun i z => u i (z i))]
    simp only [c, m, sum_sub_distrib]
  have hm : (∑ x ∈ support G A β w, mass G β w x * ∑ i, c i (x i)) = 0 := by
    simp_rw [hh, mul_sub]
    rw [sum_sub_distrib, ← sum_mul]
    unfold mean
    rw [mul_div_cancel₀ _ d.partition_pos.ne', sub_self]
  have hc := d.centered c d.partition_pos hm
  have hs := mean_sum G A β w (fun i x => (c i (x i))^2)
  change mean G A β w (fun x => (∑ i, c i (x i))^2) ≤
    1 / κ * mean G A β w (fun x => ∑ i, (c i (x i))^2) at hc
  simp_rw [hh, hs] at hc
  exact hc

/-- The effective slack hypotheses in Section 7 imply the required rate.
It suffices to have S ≥ δ dᵢ for every remaining site. -/
theorem from_slack (ha : ∀ i, A i ⊆ range q)
    (hb : ∀ i j, G.Adj i j → 0 ≤ β s(i,j) ∧ β s(i,j) ≤ 1)
    (hw : ∀ i, ∀ a ∈ A i, 0 < w i a ∧ w i a ≤ 1)
    {δ S : ℝ} (hd : 0 < δ) (hs : 0 < S)
    (hw' : ∀ i, degree G β i + S ≤ total A w i)
    (hs' : ∀ i, δ * degree G β i ≤ S) :
    Data G A β w (min (1/2) (δ/(1+δ))) q := by
  have hp (i : V) : 0 < total A w i := by
    have hn : 0 ≤ degree G β i := by
      rw [degree_eq]
      apply sum_nonneg
      intro j _
      split_ifs with h
      · exact sub_nonneg.mpr (hb i j h).2
      · exact le_rfl
    exact lt_of_lt_of_le (add_pos_of_nonneg_of_pos hn hs) (hw' i)
  refine ⟨ha, hb, hw, by positivity, hp, ?_⟩
  intro i
  refine le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (hp i).le) ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 1 + δ)]
  nlinarith [hs' i, hw' i]

/-- Section 7 variance input on any current weighted list instance. The
additional bound on individual penalties is unnecessary for this step. -/
theorem weighted_variance (ha : ∀ i, A i ⊆ range q)
    (hb : ∀ i j, G.Adj i j → 0 ≤ β s(i,j) ∧ β s(i,j) ≤ 1)
    (hw : ∀ i, ∀ a ∈ A i, 0 < w i a ∧ w i a ≤ 1)
    {δ S : ℝ} (hd : 0 < δ) (hs : 0 < S)
    (hw' : ∀ i, degree G β i + S ≤ total A w i)
    (hs' : ∀ i, δ * degree G β i ≤ S) (u : V → ℕ → ℝ) :
    variance G A β w (fun x => ∑ i, u i (x i)) ≤
      (1 / min (1/2) (δ/(1+δ))) * ∑ i, variance G A β w (fun x => u i (x i)) :=
  (from_slack ha hb hw hd hs hw' hs').spectral u

end WeightedPotts

#print axioms WeightedPotts.weighted_variance
