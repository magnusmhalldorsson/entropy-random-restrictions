import LiveProof

/-!
# Averaging one-site losses after deleting another site

The full competitor and reference are conditioned at the same value.
The proof uses two KL refinements, one revealing all remaining coordinates
and one revealing all remaining coordinates except the site being charged.
-/
noncomputable section
namespace Live
open ChoiceLaw EntropyBridge Finset Function
variable {A V : Type} [Fintype A] [DecidableEq A] [Fintype V] [DecidableEq V]

def site (x : V → A) (μ ρ : (V → A) → ℝ) (j : V) :=
  kl ρ (refresh (fun y => update y j (x j)) ρ μ)

variable {μ ρ : (V → A) → ℝ} (x : V → A) (i : V) (a : A)

omit [Fintype A] [DecidableEq A] in
theorem extend_at (y : rest i → A) :
    extend (rest i) (update x i a) y i = a := by simp [extend,rest]

omit [Fintype A] [DecidableEq A] in
theorem put_back (z : V → A) (hz : z i = a) :
    extend (rest i) (update x i a) (restrict (rest i) z) = z := by
  funext j
  by_cases h : j = i
  · subst j; rw [extend_at,hz]
  · simp [extend,rest,h,restrict]

omit [Fintype A] [DecidableEq A] in
theorem restrict_extend (y : rest i → A) :
    restrict (rest i) (extend (rest i) (update x i a) y) = y := by
  funext j
  exact extend_agree _ _ j _

theorem rest_mass (ρ : (V → A) → ℝ) :
    marginal (fun z => z i) ρ a =
      ∑ y, ρ (extend (rest i) (update x i a) y) := by
  unfold marginal
  symm
  apply sum_bij (fun y _ => extend (rest i) (update x i a) y)
  · intro y _; exact mem_filter.mpr ⟨mem_univ _, extend_at x i a y⟩
  · intro y _ y' _ e
    simpa only [restrict_extend] using congrArg (restrict (rest i)) e
  · intro z hz
    exact ⟨restrict (rest i) z,mem_univ _,put_back _ _ _ _ (mem_filter.mp hz).2⟩
  · intro _ _; rfl

theorem rest_given (ρ : (V → A) → ℝ) :
    marginal (restrict (rest i)) (given (fun z => z i) ρ a) =
      pin ρ (rest i) (update x i a) := by
  funext y
  let w := extend (rest i) (update x i a) y
  unfold marginal
  rw [sum_eq_single w]
  · rw [given, if_pos (extend_at x i a y), rest_mass x i a]
    rfl
  · intro z hz hzw
    have hn : z i ≠ a := by
      intro he
      have h := put_back x i a z he
      rw [(mem_filter.mp hz).2] at h
      exact hzw h.symm
    exact if_neg hn
  · intro hn
    exact False.elim (hn (mem_filter.mpr ⟨mem_univ _,restrict_extend x i a y⟩))

theorem site_nonneg (h : Supported ρ μ) (j : V) :
    0 ≤ site x μ ρ j := by
  apply kl_nonneg (h.refresh_right _)
  let f := fun y : V → A => update y j (x j)
  have hh := marginal_refresh h f
  exact (marginal_sum f ρ).symm.trans (by rw [← hh, marginal_sum])

theorem full_chain (h : Supported ρ μ) :
    kl (marginal (fun z => z i) ρ) (marginal (fun z => z i) μ) +
      (∑ a, marginal (fun z => z i) ρ a *
        kl (pin ρ (rest i) (update x i a)) (pin μ (rest i) (update x i a))) = kl ρ μ := by
  let f := fun z : V → A => z i
  let g := restrict (A := A) (rest i)
  have hfg : ∀ u v, (f u,g u) = (f v,g v) ↔ id u = id v := by
    intro u v
    constructor
    · intro he
      obtain ⟨h1,h2⟩ := Prod.mk.inj he
      exact (put_back x i (v i) u h1).symm.trans
        ((congrArg (extend (rest i) (update x i (v i))) h2).trans
        (put_back x i (v i) v rfl))
    · exact fun he => congrArg (fun z => (f z,g z)) he
  have hid (π : (V → A) → ℝ) : marginal id π = π := by
    funext y; simp [marginal,sum_filter]
  have h₁ := kl_same_fibres h (fun z => (f z,g z)) id hfg
  rw [hid,hid,kl_refine h f g] at h₁
  dsimp only [f,g] at h₁
  simp_rw [rest_given x i] at h₁
  exact h₁

theorem child_kl {μ ρ : (V → A) → ℝ} (h : Supported ρ μ) (hρ : ∑ y, ρ y = 1)
    (hμ : ∑ y, μ y = 1) (i : V) (x : V → A) :
    (∑ a, marginal (fun z => z i) ρ a *
        kl (pin ρ (rest i) (update x i a)) (pin μ (rest i) (update x i a))) ≤ kl ρ μ := by
  rw [← full_chain x i h]
  exact le_add_of_nonneg_left (kl_nonneg (h.map _) (by rw [marginal_sum,marginal_sum,hρ,hμ]))

theorem average_site (h : Supported ρ μ) (j : rest i) :
    (∑ a, marginal (fun z => z i) ρ a *
      site (restrict (rest i) x) (pin μ (rest i) (update x i a))
        (pin ρ (rest i) (update x i a)) j) = site x μ ρ j := by
  let f := fun z : V → A => z i
  let g := restrict (A := A) (rest i)
  let d := fun y : ↥(rest i) → A => update y j (x j)
  let e := fun y : V → A => update y j.val (x j)
  have hij : (j : V) ≠ i := (mem_erase.mp j.property).1
  have hfg : ∀ u v, (f u,g u) = (f v,g v) ↔ id u = id v := by
    intro u v
    constructor
    · intro he
      obtain ⟨h1,h2⟩ := Prod.mk.inj he
      exact (put_back x i (v i) u h1).symm.trans
        ((congrArg (extend (rest i) (update x i (v i))) h2).trans
        (put_back x i (v i) v rfl))
    · exact fun he => congrArg (fun z => (f z,g z)) he
  have hg (z : V → A) : g (e z) = d (g z) := by
    funext k
    by_cases hkj : k = j
    · subst k; simp [e,g,d,restrict]
    · have hk : (k : V) ≠ j := fun hp => hkj (Subtype.ext hp)
      simp [e,g,d,restrict,hkj,hk]
  have heq (u v : V → A) : (f u,(d ∘ g) u) = (f v,(d ∘ g) v) ↔ e u = e v := by
    simp only [comp_apply,← hg]
    have hf (z : V → A) : f (e z) = f z := update_of_ne (Ne.symm hij) _ _
    simpa only [hf,id_eq] using hfg (e u) (e v)
  have hid (π : (V → A) → ℝ) : marginal id π = π := by
    funext y; simp [marginal,sum_filter]
  have h₁ := kl_same_fibres h (fun z => (f z,g z)) id hfg
  have h₂ := kl_same_fibres h (fun z => (f z,(d ∘ g) z)) e heq
  rw [hid,hid,kl_refine h f g] at h₁
  rw [kl_refine h f (d ∘ g)] at h₂
  have h₃ (a : A) : kl (marginal g (given f ρ a)) (marginal g (given f μ a)) -
      kl (marginal (d ∘ g) (given f ρ a)) (marginal (d ∘ g) (given f μ a)) =
      site (restrict (rest i) x) (pin μ (rest i) (update x i a))
        (pin ρ (rest i) (update x i a)) j := by
    rw [← marginal_comp,← marginal_comp,kl_chain ((h.given f a).map g) d,add_sub_cancel_left]
    dsimp only [f,g]
    rw [rest_given x i a,rest_given x i a]
    rfl
  simp_rw [← h₃,mul_sub]
  rw [sum_sub_distrib]
  change _ = kl ρ (refresh e ρ μ)
  linarith only [h₁,h₂,kl_chain h e]

end Live
