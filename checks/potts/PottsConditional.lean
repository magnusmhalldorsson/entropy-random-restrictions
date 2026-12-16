import PottsScores

/-! # Identifying the heat bath with the finite conditional law -/
open Finset EntropyBridge SpectralEntropy
open scoped Classical
noncomputable section
namespace WeightedPotts.Model
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {q : ℕ} {δ S η : ℝ} (M : Model G q δ S η)

open Potts

def rest (i : V) (x : V → ℕ) : ℝ :=
  (∏ j ∈ univ.erase i, M.w j (x j)) * ∏ e ∈ mono G x, reset M.β i e

lemma split_mass (i x) : mass G M.β M.w x = M.score i x (x i) * M.rest i x := by
  rw [← pin_mass i (x i) x rfl]
  unfold mass score rest update agreeFactor
  rw [prod_mul_distrib, ← mul_prod_erase _ (fun j => M.w j (x j)) (mem_univ i)]
  ring

lemma rest_eq (i) (x y : V → ℕ) (he : ∀ j, j ≠ i → x j = y j) :
    M.rest i x = M.rest i y := by
  unfold rest
  congr 1
  · exact prod_congr rfl fun j hj => by rw [he j (mem_erase.mp hj).1]
  · unfold mono
    rw [prod_filter, prod_filter]
    apply prod_congr rfl
    intro e _
    induction e using Sym2.inductionOn with
    | _ j k =>
      by_cases hj : j = i
      · subst j; simp [reset]
      by_cases hk : k = i
      · subst k; simp [reset]
      simp [he j hj, he k hk]

lemma score_eq (i) (x y : V → ℕ) (he : ∀ j, j ≠ i → x j = y j) (a : ℕ) :
    M.score i x a = M.score i y a := by
  unfold score
  congr 1
  apply prod_congr rfl
  intro j _
  by_cases hj : j = i
  · subst j; simp [agreeFactor]
  · simp [agreeFactor, he j hj]

lemma rest_pos (i) (z : M.State) : 0 < M.rest i z.val := by
  have h : 0 < mass G M.β M.w z.val := (mem_filter.mp z.property).2
  rw [M.split_mass i] at h
  exact pos_of_mul_pos_right h (M.score_bounds i z.val (z.val i)
    (Fintype.mem_piFinset.mp (mem_filter.mp z.property).1 i)).1

lemma update_mass (i) (z : M.State) (a : ℕ) :
    mass G M.β M.w (Function.update z.val i a) = M.score i z.val a * M.rest i z.val := by
  have he : ∀ j, j ≠ i → Function.update z.val i a j = z.val j :=
    fun j hj => Function.update_of_ne hj _ _
  rw [M.split_mass i, M.score_eq i _ _ he, M.rest_eq i _ _ he, Function.update_self]

lemma one_fiber (i) (z : M.State) (f : ℕ → ℝ) :
    (∑ x ∈ fiber G M.A M.β M.w ({i} : Finset V)ᶜ z.val,
      mass G M.β M.w x * f (x i)) =
    (∑ a ∈ M.A i, M.score i z.val a * f a) * M.rest i z.val := by
  let B := (M.A i).filter fun a => 0 < M.score i z.val a
  have he : (∑ a ∈ M.A i, M.score i z.val a * f a) =
      ∑ a ∈ B, M.score i z.val a * f a := by
    symm
    refine sum_subset (filter_subset _ _) ?_
    intro a ha h
    rw [le_antisymm (not_lt.mp fun h' => h (mem_filter.mpr ⟨ha,h'⟩))
      (M.score_bounds _ _ a ha).1, zero_mul]
  rw [he, sum_mul]
  symm
  refine sum_bij (fun a _ => Function.update z.val i a) ?_ ?_ ?_ ?_
  · intro a ha
    obtain ⟨ha,hb⟩ := mem_filter.mp ha
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_, ?_⟩, ?_⟩
    · intro j
      by_cases hj : j = i
      · subst j; simpa
      rw [Function.update_of_ne hj]
      exact Fintype.mem_piFinset.mp (mem_filter.mp z.property).1 j
    · rw [M.update_mass]
      exact mul_pos hb (M.rest_pos i z)
    · intro j hj
      exact Function.update_of_ne (by simpa using hj) _ _
  · intro a _ b _ h
    simpa using congrFun h i
  · intro x hx
    obtain ⟨hx,hz⟩ := mem_filter.mp hx
    obtain ⟨hl,hp⟩ := mem_filter.mp hx
    have heq : Function.update z.val i (x i) = x := by
      funext j
      by_cases h : j = i
      · subst j; simp
      rw [Function.update_of_ne h]
      exact (hz j (by simpa using h)).symm
    refine ⟨x i, mem_filter.mpr ⟨Fintype.mem_piFinset.mp hl i, ?_⟩, heq⟩
    have h := M.update_mass i z (x i)
    rw [heq] at h
    rw [h] at hp
    exact pos_of_mul_pos_left hp (M.rest_pos i z).le
  · intro a _
    rw [M.update_mass, Function.update_self]
    ring

lemma single_law (i) (z : M.State) (a : Fin q) :
    marginal (M.site i) (given (outside M.site {i}) M.law (outside M.site {i} z)) a =
    M.kernel i z.val a.val := by
  let F := fun b : ℕ => if b = a.val then (1 : ℝ) else 0
  let e := outside M.site {i}
  have den : marginal e M.law (e z) = M.denom i z.val * M.rest i z.val / M.Z := by
    have h := M.sum_fiber {i} z (fun _ => 1)
    have he := M.one_fiber i z (fun _ => 1)
    simp only [mul_one] at h he
    exact h.trans (congrArg (· / M.Z) he)
  have num : marginal (fun x => (e x, M.site i x)) M.law (e z,a) =
      ((if a.val ∈ M.A i then M.score i z.val a.val else 0) * M.rest i z.val) / M.Z := by
    have he : marginal (fun x => (e x, M.site i x)) M.law (e z,a) =
        ∑ x : M.State with e x = e z, M.law x * F (x.val i) := by
      simp only [marginal, sum_filter, Prod.mk.injEq, F]
      apply sum_congr rfl
      intro x _
      have hi : M.site i x = a ↔ x.val i = a.val := Fin.ext_iff
      by_cases hx : e x = e z <;> simp [hx,hi]
    unfold e at he
    rw [he, M.sum_fiber {i} z (fun x => F (x i)), M.one_fiber i z F]
    simp [F, mul_ite]
  rw [marginal_given, num, den, div_div_div_cancel_right₀ M.Zpos.ne',
    mul_div_mul_right _ _ (M.rest_pos i z).ne']
  simp [kernel, ite_div]

variable {M} {π : M.State → ℝ} {U : Finset V}

lemma heat_bath (hp : Global.Pin M.site M.law U π) {i} (hi : i ∈ U) (z : M.State)
    (hz : 0 < π z) (a : Fin q) :
    marginal (M.site i) (given (outside M.site {i}) π (outside M.site {i} z)) a =
      M.kernel i z.val a.val := by
  have he : 0 < marginal (outside M.site {i}) π (outside M.site {i} z) :=
    hz.trans_le (single_le_sum (fun x _ => Global.pin_nonneg (fun y => (M.law_pos y).le) hp x)
      (mem_filter.mpr ⟨mem_univ _,rfl⟩))
  obtain ⟨y,hy,rfl⟩ := hp
  rw [(Global.refine_given _ _ _ (Global.project_outside M.site (singleton_subset_iff.mpr hi))
    hy he).2]
  exact M.single_law i z a

/-- Average over exteriors against any test constant on each fibre. -/
lemma resample (hp : Global.Pin M.site M.law U π) {i} (hi : i ∈ U)
    (a : Fin q) (R : M.State → ℝ)
    (hR : ∀ x y, outside M.site {i} x = outside M.site {i} y → R x = R y) :
    (∑ x, π x * (if M.site i x = a then R x else 0)) =
    ∑ x, π x * (M.kernel i x.val a.val * R x) := by
  let e := outside M.site {i}
  let f := fun x => if M.site i x = a then (1 : ℝ) else 0
  have hn := Global.pin_nonneg (fun y => (M.law_pos y).le) hp
  have hh (x) : π x * (M.kernel i x.val a.val * R x) =
      π x * (Reveal.predict π f e (e x) * R x) := by
    rcases (hn x).eq_or_lt with hx|hx
    · simp [← hx]
    rw [← heat_bath hp hi x hx a]
    simp [Reveal.predict, f, marginal, sum_filter, e, mul_ite]
  simp_rw [hh]
  rw [← sum_fiberwise univ e (fun x => π x * (if M.site i x = a then R x else 0)),
    ← sum_fiberwise univ e (fun x => π x * (Reveal.predict π f e (e x) * R x))]
  apply sum_congr rfl
  intro y _
  by_cases h : ∃ x, e x = y
  · obtain ⟨z,rfl⟩ := h
    calc
      _ = (∑ x with e x = e z, π x * f x) * R z := by
        rw [sum_mul]
        refine sum_congr rfl fun x hx => ?_
        rw [hR x z (mem_filter.mp hx).2]
        simp [f, mul_ite, ite_mul]
      _ = _ := by
        rw [← Reveal.fibre_average hn, mul_assoc, marginal, sum_mul]
        refine sum_congr rfl fun x hx => ?_
        rw [(mem_filter.mp hx).2,hR x z (mem_filter.mp hx).2]
  · push Not at h
    simp [h]

end WeightedPotts.Model
