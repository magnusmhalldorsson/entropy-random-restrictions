import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Entropy retained under independent restrictions, and absorption

These are two finite-dimensional reductions from the random restrictions argument.
The first takes as input inequalities for the drops of a real set function.  The
second takes as inputs a regular/exceptional decomposition, budgets, and existence
of a finite instance-specific bound.  Neither assumes the asserted uniform bound.
The probability-specific steps supplying these inputs are separate obligations.
-/

noncomputable section
namespace EntropyBridge

section Retention

variable {ι : Type*} [DecidableEq ι]

/-- Independently retain each entry with probability p, then evaluate D on the
retained set. The recursive definition conditions on inclusion of the first site. -/
def keep : List ι → ℝ → (Finset ι → ℝ) → ℝ
  | [], _, D => D ∅
  | i :: sites, p, D =>
      p * keep sites p (fun U => D (insert i U)) + (1 - p) * keep sites p D

/-- Total drop in the residual divergence when one of the free sites is exposed. -/
def drops (D : Finset ι → ℝ) (U : Finset ι) : ℝ :=
  ∑ i ∈ U, (D U - D (U.erase i))

theorem keep_one (sites : List ι) (D : Finset ι → ℝ) :
    keep sites 1 D = D sites.toFinset := by
  induction sites generalizing D with
  | nil => simp [keep]
  | cons i sites ih => simp [keep, ih]

theorem keep_mono (sites : List ι) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    {f g : Finset ι → ℝ} (h : ∀ U ⊆ sites.toFinset, f U ≤ g U) :
    keep sites p f ≤ keep sites p g := by
  induction sites generalizing f g with
  | nil => exact h ∅ (Finset.empty_subset _)
  | cons i sites ih =>
    simp only [keep]
    apply add_le_add
    · apply mul_le_mul_of_nonneg_left _ hp
      exact ih fun U hU => h (insert i U) (by
        rw [List.toFinset_cons]
        exact Finset.insert_subset_insert i hU)
    · apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hp')
      exact ih fun U hU => h U (by
        rw [List.toFinset_cons]
        exact hU.trans (Finset.subset_insert _ _))

theorem keep_mul (sites : List ι) (p a : ℝ) (D : Finset ι → ℝ) :
    keep sites p (fun U => a * D U) = a * keep sites p D := by
  induction sites generalizing D with
  | nil => rfl
  | cons i sites ih =>
    simp only [keep, ih]
    ring

private theorem drops_insert (D : Finset ι → ℝ) (U : Finset ι) (i : ι) (hi : i ∉ U) :
    drops D (insert i U) =
      D (insert i U) - D U + drops (fun V => D (insert i V)) U := by
  unfold drops
  rw [Finset.sum_insert hi, Finset.erase_insert hi]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hij : i ≠ j := fun e => hi (e.symm ▸ hj)
  rw [Finset.erase_insert_of_ne hij]

private theorem keep_insert (sites : List ι) (p : ℝ) (i : ι) (hi : i ∉ sites)
    (D : Finset ι → ℝ) :
    keep sites p (fun U => drops D (insert i U)) =
      keep sites p (fun U => D (insert i U)) - keep sites p D +
        keep sites p (drops (fun U => D (insert i U))) := by
  have key (V : Finset ι) (hV : i ∉ V) (L : List ι) (hL : i ∉ L) :
      keep L p (fun U => drops D (insert i (U ∪ V))) =
        keep L p (fun U => D (insert i (U ∪ V))) - keep L p (fun U => D (U ∪ V)) +
        keep L p (fun U => drops (fun W => D (insert i W)) (U ∪ V)) := by
    induction L generalizing V with
    | nil => simpa [keep] using drops_insert D V i hV
    | cons j L ih =>
      have hj : i ≠ j := fun h => hL (List.mem_cons.mpr (.inl h))
      have hL' : i ∉ L := fun h => hL (List.mem_cons.mpr (.inr h))
      have hv' : i ∉ insert j V := by simp [hj, hV]
      have hset (U : Finset ι) : insert j U ∪ V = U ∪ insert j V := by
        ext k
        simp only [Finset.mem_union, Finset.mem_insert]
        tauto
      simp only [keep, hset, ih (insert j V) hv' hL', ih V hV hL']
      ring
  simpa using key ∅ (by simp) sites hi

/-- Russo-type derivative identity, with no independence or entropy assumption
on D. The nodup hypothesis is essential for counting a removed site once. -/
theorem keep_hasDerivAt (sites : List ι) (hn : sites.Nodup)
    (D : Finset ι → ℝ) {p : ℝ} (hp : 0 < p) :
    HasDerivAt (fun q => keep sites q D) (keep sites p (drops D) / p) p := by
  induction sites generalizing D with
  | nil => simpa [keep, drops] using hasDerivAt_const p (D ∅)
  | cons i sites ih =>
    obtain ⟨hi, hn'⟩ := List.nodup_cons.mp hn
    have h₁ := (hasDerivAt_id' p).fun_mul (ih hn' (fun U => D (insert i U)))
    have h₂ := ((hasDerivAt_const p (1 : ℝ)).fun_sub (hasDerivAt_id' p)).fun_mul (ih hn' D)
    simp only [keep]
    rw [keep_insert sites p i hi D]
    convert h₁.fun_add h₂ using 1
    field_simp
    ring

/-- Entropic independence on every residual set implies retention with the
exact exponent A.  The input is the sum of *one-site* drops for each set.
The conclusion concerns a random set of arbitrary size. -/
theorem retain (sites : List ι) (hn : sites.Nodup) (D : Finset ι → ℝ)
    (A : ℝ) (hei : ∀ U ⊆ sites.toFinset, drops D U ≤ A * D U)
    {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) :
    p ^ A * D sites.toFinset ≤ keep sites p D := by
  let f (x : ℝ) := keep sites x D * x ^ (-A)
  let df (x : ℝ) := (keep sites x (drops D) - A * keep sites x D) * x ^ (-A) / x
  have hd (x : ℝ) (hx : 0 < x) : HasDerivAt f (df x) x := by
    have hr := Real.hasDerivAt_rpow_const (p := -A) (Or.inl hx.ne')
    have h := (keep_hasDerivAt sites hn D hx).fun_mul hr
    rw [Real.rpow_sub_one hx.ne'] at h
    unfold f df
    convert h using 1
    ring
  have hm : AntitoneOn f (Set.Icc p 1) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) (f' := df)
    · exact fun x hx => (hd x (lt_of_lt_of_le hp hx.1)).continuousAt.continuousWithinAt
    · exact fun x hx =>
        (hd x (lt_of_lt_of_le hp (interior_subset hx).1)).hasDerivWithinAt
    · intro x hx
      have hI : x ∈ Set.Icc p 1 := interior_subset hx
      have hx₀ := lt_of_lt_of_le hp hI.1
      have hdrop := keep_mono sites hx₀.le hI.2 hei
      rw [keep_mul] at hdrop
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hdrop)
          (Real.rpow_pos_of_pos hx₀ _).le) hx₀.le
  have h := hm (Set.left_mem_Icc.mpr hp') (Set.right_mem_Icc.mpr hp') hp'
  unfold f at h
  rw [keep_one, Real.one_rpow, mul_one, Real.rpow_neg hp.le, ← div_eq_mul_inv] at h
  rw [mul_comm]
  exact (le_div_iff₀ (Real.rpow_pos_of_pos hp A)).mp h

end Retention

section Absorption

variable {α β ι ζ : Type*} [Fintype β] [Fintype ι] [Fintype ζ]

/-- A column budget may be applied after summing over restrictions. -/
theorem weighted_cost (w : β → ℝ) (g : β → ι → ℝ) (e : ι → ℝ)
    (he : ∀ i, 0 ≤ e i) {B : ℝ} (hcol : ∀ i, ∑ u, w u * g u i ≤ B) :
    (∑ u, w u * ∑ i, g u i * e i) ≤ B * ∑ i, e i := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ => ?_
  simpa only [Finset.sum_mul, mul_assoc] using mul_le_mul_of_nonneg_right (hcol i) (he i)

/-- The infimum is admissible even if some costs vanish or the competitors are
infinite in number. Existence of a finite bound is only an input for this instance. -/
private theorem optimal_bound (D E : α → ℝ) (he : ∀ x, 0 ≤ E x)
    (hfinite : ∃ c : ℝ, 0 ≤ c ∧ ∀ x, D x ≤ c * E x) :
    ∃ C : ℝ, 0 ≤ C ∧ (∀ x, D x ≤ C * E x) ∧
      ∀ c : ℝ, 0 ≤ c → (∀ x, D x ≤ c * E x) → C ≤ c := by
  let S := {c : ℝ | 0 ≤ c ∧ ∀ x, D x ≤ c * E x}
  have hs : S.Nonempty := hfinite
  have hb : BddBelow S := ⟨0, fun _ hc => hc.1⟩
  refine ⟨sInf S, le_csInf hs (fun _ hc => hc.1), ?_, fun c hc h => csInf_le hb ⟨hc, h⟩⟩
  intro x
  rcases (he x).eq_or_lt with hx | hx
  · obtain ⟨c, _, h⟩ := hfinite
    simpa only [← hx, mul_zero] using h x
  · rw [← div_le_iff₀ hx]
    exact le_csInf hs fun c hc => (div_le_iff₀ hx).mpr (hc.2 x)

/-- The exceptional-site absorption argument.

* x ranges over **all** pinned problems together with supported competitors.
* u indexes the possible restrictions, z their exterior assignments.
* lift x u z is the competitor with the same exceptional marginal as the
  conditional competitor and the reference conditional on the regular sites.
* reg and exc are the two *separate* local estimates, averaged over z.
  In particular exc concerns the local costs of a different competitor.
* hfinite is an arbitrary finite bound for this instance, with no uniformity.
  Its value does not occur in the conclusion.

Only nonnegativity of the averaging weights is used, so the result also
applies when zero-weight outcomes have been added to a common index type. -/
theorem absorb
    (D : α → ℝ) (e : α → ι → ℝ) (w : α → β → ℝ)
    (rest : α → β → ℝ) (g b : α → β → ι → ℝ)
    (cond : α → β → ζ → ℝ) (lift : α → β → ζ → α)
    (θ γ B : ℝ) (hθ : 0 < θ) (hγ : 0 ≤ γ) (hγ' : γ < 1) (hB : 0 ≤ B)
    (he : ∀ x i, 0 ≤ e x i) (hw : ∀ x u, 0 ≤ w x u)
    (hc : ∀ x u z, 0 ≤ cond x u z)
    (hfinite : ∃ c : ℝ, 0 ≤ c ∧ ∀ x, D x ≤ c * ∑ i, e x i)
    (ret : ∀ x, θ * D x ≤ ∑ u, w x u * rest x u)
    (reg : ∀ x u, rest x u ≤ (∑ i, g x u i * e x i) +
      ∑ z, cond x u z * D (lift x u z))
    (exc : ∀ x u, (∑ z, cond x u z * ∑ i, e (lift x u z) i) ≤
      ∑ i, b x u i * e x i)
    (hg : ∀ x i, ∑ u, w x u * g x u i ≤ B)
    (hb : ∀ x i, ∑ u, w x u * b x u i ≤ γ * θ) :
    ∀ x, D x ≤ B / ((1 - γ) * θ) * ∑ i, e x i := by
  let E (x : α) := ∑ i, e x i
  have hE (x : α) : 0 ≤ E x := Finset.sum_nonneg fun i _ => he x i
  obtain ⟨C, hC, good, best⟩ := optimal_bound D E hE hfinite
  have one (x : α) (u : β) :
      rest x u ≤ ∑ i, (g x u i + C * b x u i) * e x i := by
    simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    apply (reg x u).trans
    refine add_le_add le_rfl (le_trans ?_ (mul_le_mul_of_nonneg_left (exc x u) hC))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    rw [mul_left_comm C]
    exact mul_le_mul_of_nonneg_left (good (lift x u z)) (hc x u z)
  have improved (x : α) : D x ≤ (B + C * (γ * θ)) / θ * E x := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hθ, mul_comm (D x)]
    apply (ret x).trans
    refine le_trans (Finset.sum_le_sum fun u _ =>
      mul_le_mul_of_nonneg_left (one x u) (hw x u)) ?_
    apply weighted_cost (w x) (fun u i => g x u i + C * b x u i) (e x) (he x)
    intro i
    simp only [mul_add, Finset.sum_add_distrib, mul_left_comm (w x _) C, ← Finset.mul_sum]
    exact add_le_add (hg x i) (mul_le_mul_of_nonneg_left (hb x i) hC)
  have hC' := best _ (div_nonneg (add_nonneg hB
    (mul_nonneg hC (mul_nonneg hγ hθ.le))) hθ.le) improved
  have hfinal : C ≤ B / ((1 - γ) * θ) := by
    rw [le_div_iff₀ (mul_pos (sub_pos.mpr hγ') hθ)]
    linarith only [(le_div_iff₀ hθ).mp hC']
  exact fun x => (good x).trans (mul_le_mul_of_nonneg_right hfinal (hE x))

end Absorption

section FiniteKL

variable {Ω I J K : Type*} [Fintype Ω] [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq K]

/-- Nonnegative finite masses with the support of ρ contained in that of π.
Normalisation is unnecessary for the identities below. -/
structure Supported (ρ π : Ω → ℝ) : Prop where
  left : ∀ x, 0 ≤ ρ x
  right : ∀ x, 0 ≤ π x
  support : ∀ x, 0 < ρ x → 0 < π x

/-- Finite relative entropy, used only when the support condition holds.
Zero terms vanish under Lean's convention for real logarithms. -/
def kl (ρ π : Ω → ℝ) : ℝ := ∑ x, ρ x * Real.log (ρ x / π x)

/-- Marginal under an observation f. -/
def marginal (f : Ω → I) (ρ : Ω → ℝ) (i : I) : ℝ := ∑ x with f x = i, ρ x

/-- Keep the observed marginal of ρ and draw the remainder from π given f.
For f the exterior of a site this is one heat-bath update; for f the exceptional
coordinates it is the auxiliary competitor in the proof of absorption. -/
def refresh (f : Ω → I) (ρ π : Ω → ℝ) (x : Ω) : ℝ :=
  π x * (marginal f ρ (f x) / marginal f π (f x))

variable {ρ π : Ω → ℝ}

theorem marginal_sum (f : Ω → I) (ρ : Ω → ℝ) :
    ∑ i, marginal f ρ i = ∑ x, ρ x := Finset.sum_fiberwise _ _ _

omit [Fintype J] in
theorem marginal_comp (f : Ω → I) (g : I → J) (ρ : Ω → ℝ) :
    marginal g (marginal f ρ) = marginal (g ∘ f) ρ := by
  funext j
  unfold marginal
  rw [Finset.sum_fiberwise_eq_sum_filter]
  simp

theorem marginal_test (f : Ω → I) (ρ : Ω → ℝ) (φ : I → ℝ) :
    ∑ i, marginal f ρ i * φ i = ∑ x, ρ x * φ (f x) := by
  rw [← Finset.sum_fiberwise Finset.univ f (fun x => ρ x * φ (f x))]
  apply Finset.sum_congr rfl
  intro i _
  rw [marginal, Finset.sum_mul]
  exact Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]

omit [Fintype I] in
private theorem le_marginal (f : Ω → I) (h : ∀ x, 0 ≤ ρ x) (x : Ω) :
    ρ x ≤ marginal f ρ (f x) :=
  Finset.single_le_sum (fun y _ => h y) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)

omit [Fintype I] in
theorem Supported.map (h : Supported ρ π) (f : Ω → I) :
    Supported (marginal f ρ) (marginal f π) := by
  refine ⟨fun _ => Finset.sum_nonneg fun x _ => h.left x,
    fun _ => Finset.sum_nonneg fun x _ => h.right x, ?_⟩
  intro i hi
  by_contra! h0
  apply (not_le.mpr hi)
  apply Finset.sum_nonpos
  intro x hx
  by_contra! hx'
  have hπ := (h.support x hx').trans_le (le_marginal f h.right x)
  rw [(Finset.mem_filter.mp hx).2] at hπ
  exact (not_le.mpr hπ) h0

omit [Fintype I] in
theorem Supported.refresh_left (h : Supported ρ π) (f : Ω → I) :
    Supported (refresh f ρ π) π := by
  refine ⟨fun x => mul_nonneg (h.right x)
    (div_nonneg ((h.map f).left _) ((h.map f).right _)), h.right, ?_⟩
  intro x hx
  rcases (h.right x).eq_or_lt with h0 | hpos
  · simp [refresh, ← h0] at hx
  · exact hpos

omit [Fintype I] in
theorem Supported.refresh_right (h : Supported ρ π) (f : Ω → I) :
    Supported ρ (refresh f ρ π) := by
  refine ⟨h.left, (h.refresh_left f).left, ?_⟩
  intro x hx
  exact mul_pos (h.support x hx)
    (div_pos (hx.trans_le (le_marginal f h.left x))
      ((h.support x hx).trans_le (le_marginal f h.right x)))

omit [Fintype I] in
theorem marginal_refresh (h : Supported ρ π) (f : Ω → I) :
    marginal f (refresh f ρ π) = marginal f ρ := by
  funext i
  calc
    marginal f (refresh f ρ π) i =
        marginal f π i * (marginal f ρ i / marginal f π i) := by
      unfold marginal refresh
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]; rfl
    _ = marginal f ρ i := by
      rcases ((h.map f).left i).eq_or_lt with hh | hh
      · simp [← hh]
      · exact mul_div_cancel₀ _ ((h.map f).support i hh).ne'

theorem kl_self (ρ : Ω → ℝ) : kl ρ ρ = 0 := by
  apply Finset.sum_eq_zero
  intro x _
  by_cases h : ρ x = 0
  · simp [h]
  · simp [div_self h]

theorem kl_nonneg (h : Supported ρ π) (heq : ∑ x, ρ x = ∑ x, π x) :
    0 ≤ kl ρ π := by
  have zero : (∑ x, (ρ x - π x)) = 0 := by rw [Finset.sum_sub_distrib, heq, sub_self]
  rw [← zero]
  apply Finset.sum_le_sum
  intro x _
  rcases (h.left x).eq_or_lt with hx | hx
  · simpa [← hx] using h.right x
  · have hp := h.support x hx
    have hh := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos hp hx)) hx.le
    rw [Real.log_div hp.ne' hx.ne', mul_sub (ρ x) (π x / ρ x),
      mul_div_cancel₀ _ hx.ne', mul_one] at hh
    rw [Real.log_div hx.ne' hp.ne']
    linarith only [hh]

/-- Chain rule in the form relevant to a heat-bath update.  The second term
is the expected conditional relative entropy in the fibres of f. -/
theorem kl_chain (h : Supported ρ π) (f : Ω → I) :
    kl ρ π = kl (marginal f ρ) (marginal f π) + kl ρ (refresh f ρ π) := by
  unfold kl
  rw [marginal_test f ρ (fun i => Real.log (marginal f ρ i / marginal f π i)),
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rcases (h.left x).eq_or_lt with hx | hx
  · simp [← hx]
  · have hr := (h.refresh_right f).support x hx
    have hp := h.support x hx
    have hm := hx.trans_le (le_marginal f h.left x)
    have hd := div_pos hm ((h.map f).support _ hm)
    rw [Real.log_div hx.ne' hp.ne', Real.log_div hx.ne' hr.ne', refresh,
      Real.log_mul hp.ne' hd.ne']
    ring

/-- Refreshing the complement removes all divergence except the divergence
of the preserved marginal, including for laws with forbidden states. -/
theorem kl_refresh (h : Supported ρ π) (f : Ω → I) :
    kl (refresh f ρ π) π = kl (marginal f ρ) (marginal f π) := by
  have idem : refresh f (refresh f ρ π) π = refresh f ρ π := by
    funext x
    change π x * (marginal f (refresh f ρ π) (f x) / marginal f π (f x)) = _
    rw [marginal_refresh h f]
    rfl
  rw [kl_chain (h.refresh_left f) f, idem, kl_self, add_zero, marginal_refresh h f]

theorem kl_marginal_le (h : Supported ρ π) (f : Ω → I) :
    kl (marginal f ρ) (marginal f π) ≤ kl ρ π := by
  have heq : ∑ x, ρ x = ∑ x, refresh f ρ π x := by
    rw [← marginal_sum f ρ, ← marginal_sum f (refresh f ρ π), marginal_refresh h f]
  rw [kl_chain h f]
  exact le_add_of_nonneg_right (kl_nonneg (h.refresh_right f) heq)

/-- After refreshing the complement of the exceptional set f, the conditional
cost at a site whose exterior is g is at most the divergence lost by reducing
the observation f to its part shared with g. The common part is described by
two deterministic projections r and s. If the site is regular, r is the identity
and this upper bound is zero. -/
theorem lifted_cost_le (h : Supported ρ π) (f : Ω → I) (g : Ω → J)
    (r : I → K) (s : J → K) (shared : s ∘ g = r ∘ f) :
    kl (refresh f ρ π) (refresh g (refresh f ρ π) π) ≤
      kl (marginal f ρ) (marginal f π) -
        kl (marginal (r ∘ f) ρ) (marginal (r ∘ f) π) := by
  have hp := h.refresh_left f
  have h1 := kl_marginal_le (hp.map g) s
  rw [marginal_comp, marginal_comp, shared, ← marginal_comp f r (refresh f ρ π),
    marginal_refresh h f, marginal_comp] at h1
  have h2 := kl_chain hp g
  rw [kl_refresh h f] at h2
  linarith only [h1, h2]

/-- Conditional law on the original space, with zeros outside the fibre.
For an empty fibre the definition evaluates to zero. -/
def given (f : Ω → I) (ρ : Ω → ℝ) (i : I) (x : Ω) : ℝ :=
  if f x = i then ρ x / marginal f ρ i else 0

private theorem fibre_term {r t R T : ℝ} (hr : 0 ≤ r) (ht : 0 < r → 0 < t)
    (hR : 0 < r → 0 < R) (hT : 0 < r → 0 < T) :
    r * Real.log (r / (t * (R / T))) =
      R * (r / R * Real.log (r / R / (t / T))) := by
  rcases hr.eq_or_lt with h0 | hpos
  · simp [← h0]
  · have h₁ := (ht hpos).ne'
    have h₂ := (hR hpos).ne'
    have h₃ := (hT hpos).ne'
    have eq : r / (t * (R / T)) = r / R / (t / T) := by
      field_simp
    rw [eq, ← mul_assoc R, mul_div_cancel₀ _ h₂]

/-- The entropy of a law relative to its refresh is the average, under the
competitor's observed marginal, of conditional relative entropies. -/
theorem kl_conditional (h : Supported ρ π) (f : Ω → I) :
    kl ρ (refresh f ρ π) =
      ∑ i, marginal f ρ i * kl (given f ρ i) (given f π i) := by
  unfold kl
  rw [← Finset.sum_fiberwise Finset.univ f (fun x => ρ x * Real.log (ρ x / refresh f ρ π x))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : f x = i
  · subst i
    simp only [if_true, given, refresh]
    exact fibre_term (h.left x) (h.support x)
      (fun hr => hr.trans_le (le_marginal f h.left x))
      (fun hr => (h.support x hr).trans_le (le_marginal f h.right x))
  · simp [given, hx]

omit [Fintype I] [Fintype J] in
theorem marginal_given (f : Ω → I) (g : Ω → J) (ρ : Ω → ℝ) (i : I) (j : J) :
    marginal g (given f ρ i) j =
      marginal (fun x => (f x, g x)) ρ (i, j) / marginal f ρ i := by
  unfold marginal given
  rw [div_eq_mul_inv, Finset.sum_mul, Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hf : f x = i <;> by_cases hg : g x = j <;>
    simp [hf, hg, div_eq_mul_inv, marginal]

/-- Revealing g after f increases the marginal divergence by the expected
divergence of the conditional marginals of g. -/
theorem kl_refine (h : Supported ρ π) (f : Ω → I) (g : Ω → J) :
    kl (marginal (fun x => (f x, g x)) ρ) (marginal (fun x => (f x, g x)) π) =
      kl (marginal f ρ) (marginal f π) +
        ∑ i, marginal f ρ i * kl (marginal g (given f ρ i)) (marginal g (given f π i)) := by
  let pair (x : Ω) := (f x, g x)
  have hp := h.map pair
  rw [kl_chain hp Prod.fst, marginal_comp, marginal_comp]
  apply congrArg (fun t => kl (marginal f ρ) (marginal f π) + t)
  unfold kl
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [marginal_given, marginal_given, refresh, marginal_comp, marginal_comp]
  exact fibre_term (hp.left (i,j)) (hp.support _)
    (fun hr => hr.trans_le (by
      have hh := le_marginal Prod.fst hp.left (i,j)
      rw [marginal_comp] at hh
      exact hh))
    (fun hr => (hp.support _ hr).trans_le (by
      have hh := le_marginal Prod.fst hp.right (i,j)
      rw [marginal_comp] at hh
      exact hh))

/-- Observations with the same fibres reveal the same divergence. -/
theorem kl_same_fibres (h : Supported ρ π) (f : Ω → I) (g : Ω → J)
    (he : ∀ x y, f x = f y ↔ g x = g y) :
    kl (marginal f ρ) (marginal f π) = kl (marginal g ρ) (marginal g π) := by
  have hm (r : Ω → ℝ) (x : Ω) : marginal f r (f x) = marginal g r (g x) := by
    unfold marginal
    simp only [he]
  have hr : refresh f ρ π = refresh g ρ π := by
    funext x
    unfold refresh
    rw [hm, hm]
  rw [← kl_refresh h f, ← kl_refresh h g, hr]

end FiniteKL

section PinnedEI

variable {Ω ι X : Type*} [Fintype Ω] [Fintype ι] [Fintype X]
  [DecidableEq ι] [DecidableEq X]

/-- Observe exactly the coordinates outside U. Each assignment x has value
v i x at i. Forbidden assignments can be omitted from Ω or given zero mass. -/
def outside (v : ι → Ω → X) (U : Finset ι) (x : Ω) (j : ι) : Option X :=
  if j ∈ U then none else some (v j x)

/-- Residual divergence averaged over the exterior, by kl_conditional. -/
def residual (v : ι → Ω → X) (ρ π : Ω → ℝ) (U : Finset ι) :=
  kl ρ (refresh (outside v U) ρ π)

omit [Fintype Ω] [Fintype ι] [Fintype X] [DecidableEq X] in
private theorem outside_erase (v : ι → Ω → X) (U : Finset ι) (i : ι) (x y : Ω) :
    outside v (U.erase i) x = outside v (U.erase i) y ↔
      (outside v U x, v i x) = (outside v U y, v i y) := by
  rw [Prod.mk.injEq]
  constructor
  · intro h
    constructor
    · funext j
      by_cases hj : j ∈ U
      · simp [outside, hj]
      · simpa [outside, hj] using congrFun h j
    · simpa [outside] using congrFun h i
  · rintro ⟨h, hi⟩
    funext j
    by_cases hj : j = i
    · subst j
      simp [outside, hi]
    · simpa [outside, hj] using congrFun h j

variable {ρ π : Ω → ℝ}

/-- The one-site drop in the set function is precisely an expected marginal
divergence in the pinned problems. -/
theorem residual_drop (h : Supported ρ π) (v : ι → Ω → X) (U : Finset ι) (i : ι) :
    residual v ρ π U - residual v ρ π (U.erase i) =
      ∑ y, marginal (outside v U) ρ y *
        kl (marginal (v i) (given (outside v U) ρ y))
          (marginal (v i) (given (outside v U) π y)) := by
  have h₁ := kl_chain h (outside v U)
  have h₂ := kl_chain h (outside v (U.erase i))
  rw [kl_same_fibres h _ (fun x => (outside v U x, v i x)) (outside_erase v U i),
    kl_refine h (outside v U) (v i)] at h₂
  unfold residual
  linarith only [h₁, h₂]

/-- Entropic independence at each feasible pinning, for the chosen competitor.
It suffices to check exterior events of positive competitor probability.
No lower bound on a positive marginal is used. -/
def PinnedEI (v : ι → Ω → X) (ρ π : Ω → ℝ) (A : ℝ) : Prop :=
  ∀ (U : Finset ι) (y : ι → Option X), 0 < marginal (outside v U) ρ y →
    (∑ i ∈ U, kl (marginal (v i) (given (outside v U) ρ y))
      (marginal (v i) (given (outside v U) π y))) ≤
      A * kl (given (outside v U) ρ y) (given (outside v U) π y)


theorem pinned_drops (h : Supported ρ π) (v : ι → Ω → X) (A : ℝ)
    (hei : PinnedEI v ρ π A) (U : Finset ι) :
    drops (residual v ρ π) U ≤ A * residual v ρ π U := by
  unfold drops
  simp only [residual_drop h v U]
  rw [Finset.sum_comm, residual, kl_conditional h, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [← Finset.mul_sum, mul_left_comm A]
  rcases ((h.map (outside v U)).left y).eq_or_lt with hy | hy
  · simp [← hy]
  · exact mul_le_mul_of_nonneg_left (hei U y hy) hy.le

theorem residual_full (h : Supported ρ π) (v : ι → Ω → X)
    (heq : ∑ x, ρ x = ∑ x, π x) :
    residual v ρ π Finset.univ = kl ρ π := by
  have hm : marginal (outside v Finset.univ) ρ = marginal (outside v Finset.univ) π := by
    funext y
    have hall (x : Ω) : outside v Finset.univ x = (fun _ => none) := by
      funext i
      simp [outside]
    by_cases hy : (fun _ : ι => (none : Option X)) = y
    · simpa [marginal, hall, hy] using heq
    · simp [marginal, hall, hy]
  have hc := kl_chain h (outside v Finset.univ)
  rw [hm, kl_self, zero_add] at hc
  exact hc.symm

/-- Bernoulli retention from entropic independence for finite laws. This
specialises the analytic result to KL divergence and derives the required
setwise drop inequalities directly from pinned one-site marginal bounds. -/
theorem retain_kl (h : Supported ρ π) (v : ι → Ω → X)
    (heq : ∑ x, ρ x = ∑ x, π x) (A : ℝ) (hei : PinnedEI v ρ π A)
    {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) :
    p ^ A * kl ρ π ≤ keep (Finset.univ : Finset ι).toList p (residual v ρ π) := by
  have hr := retain (Finset.univ : Finset ι).toList (Finset.nodup_toList _)
    (residual v ρ π) A (fun U _ => pinned_drops h v A hei U) hp hp'
  simpa only [Finset.toList_toFinset, residual_full h v heq] using hr

end PinnedEI

section UniformEI

variable {Ω I J ι X : Type*} [Fintype Ω] [Fintype I] [Fintype J]
  [DecidableEq I] [DecidableEq J] [Fintype ι] [Fintype X]
  [DecidableEq ι] [DecidableEq X] {ρ π : Ω → ℝ}

omit [Fintype I] in
theorem given_sum (f : Ω → I) (ρ : Ω → ℝ) {i : I} (hi : 0 < marginal f ρ i) :
    (∑ x, given f ρ i x) = 1 := by
  unfold given
  rw [← Finset.sum_filter]
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  exact mul_inv_cancel₀ hi.ne'

omit [Fintype I] in
theorem Supported.given (h : Supported ρ π) (f : Ω → I) (i : I) :
    Supported (given f ρ i) (given f π i) := by
  constructor
  · intro x
    unfold EntropyBridge.given
    split
    · exact div_nonneg (h.left x) ((h.map f).left _)
    · exact le_rfl
  · intro x
    unfold EntropyBridge.given
    split
    · exact div_nonneg (h.right x) ((h.map f).right _)
    · exact le_rfl
  · intro x hx
    by_cases he : f x = i
    · subst i
      simp only [EntropyBridge.given, if_true] at hx ⊢
      have hr : 0 < ρ x := by
        rcases (h.left x).eq_or_lt with h0 | hpos
        · simp [← h0] at hx
        · exact hpos
      exact div_pos (h.support x hr) ((h.support x hr).trans_le (le_marginal f h.right x))
    · simp [EntropyBridge.given, he] at hx

/-- A site outside the exceptional set has precisely zero cost for the lifted
competitor. The exterior g determines the entire exceptional observation f. -/
theorem lifted_regular_zero (h : Supported ρ π) (f : Ω → I) (g : Ω → J)
    (s : J → I) (shared : s ∘ g = f) :
    kl (refresh f ρ π) (refresh g (refresh f ρ π) π) = 0 := by
  have upper := lifted_cost_le h f g id s shared
  have lower := kl_marginal_le (h.refresh_left f) g
  have chain := kl_chain (h.refresh_left f) g
  simp only [Function.id_comp, sub_self] at upper
  linarith only [upper, lower, chain]

/-- Reference-law-only premise: entropic independence after each feasible
pinning, for every probability law supported by the pinned reference law. -/
def UniformEI (v : ι → Ω → X) (π : Ω → ℝ) (A : ℝ) : Prop :=
  ∀ (U : Finset ι) (y : ι → Option X), 0 < marginal (outside v U) π y →
    ∀ τ : Ω → ℝ, Supported τ (given (outside v U) π y) → (∑ x, τ x) = 1 →
      (∑ i ∈ U, kl (marginal (v i) τ)
        (marginal (v i) (given (outside v U) π y))) ≤
        A * kl τ (given (outside v U) π y)

/-- The random restriction lower bound from uniform entropic independence,
with the conditional expectation and independent selection written explicitly. -/
theorem retain_uniform (v : ι → Ω → X) (A : ℝ) (hei : UniformEI v π A)
    (h : Supported ρ π) (hρ : ∑ x, ρ x = 1) (hπ : ∑ x, π x = 1)
    {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) :
    p ^ A * kl ρ π ≤ keep (Finset.univ : Finset ι).toList p
      (fun U => ∑ y, marginal (outside v U) ρ y *
        kl (given (outside v U) ρ y) (given (outside v U) π y)) := by
  have hi : PinnedEI v ρ π A := by
    intro U y hy
    exact hei U y ((h.map _).support y hy) _ (h.given _ y) (given_sum _ _ hy)
  have hr : residual v ρ π = fun U => ∑ y, marginal (outside v U) ρ y *
      kl (given (outside v U) ρ y) (given (outside v U) π y) := by
    funext U
    exact kl_conditional h (outside v U)
  rw [← hr]
  exact retain_kl h v (hρ.trans hπ.symm) A hi hp hp'

end UniformEI

end EntropyBridge
