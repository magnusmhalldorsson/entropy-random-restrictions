import EntropyBridge

/-!
# The minimal disconnected support argument

Ω is the feasible support after a pinning, so the reference law is strictly
positive on Ω. A path consists entirely of points of Ω. No connectivity or
tensorisation constant for the whole support is assumed. The all-regular
estimate is needed only in the event that the fixed full-set partition has
no exceptional sites.
-/

noncomputable section
namespace EntropyBridge

variable {Ω ι X : Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι] [DecidableEq X]

/-- Two supported states differ at most at one free site. -/
def Move (v : ι → Ω → X) (x y : Ω) : Prop :=
  ∃ i, ∀ j, j ≠ i → v j x = v j y

omit [Fintype Ω] [Fintype ι] [DecidableEq ι] [DecidableEq X] in
theorem move_symm (v : ι → Ω → X) : Symmetric (Move v) := by
  rintro x y ⟨i, hi⟩
  exact ⟨i, fun j hj => (hi j hj).symm⟩

section Conditioning

variable {π : Ω → ℝ}

/-- Conditioning a strictly positive reference law on a nontrivial event
gives a supported probability law of strictly positive relative entropy. -/
theorem component_competitor (hπ : ∀ x, 0 < π x) (hnorm : ∑ x, π x = 1)
    (c : Ω → Bool) {a b : Ω} (ha : c a = true) (hb : c b = false) :
    Supported (given c π true) π ∧ (∑ x, given c π true x) = 1 ∧
      0 < kl (given c π true) π := by
  have hm : 0 < marginal c π true :=
    Finset.sum_pos' (fun x _ => (hπ x).le)
      ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, hπ a⟩
  have hm' : marginal c π true < 1 := by
    rw [← hnorm]
    exact Finset.sum_lt_sum_of_subset (Finset.filter_subset _ _) (Finset.mem_univ b)
      (by simp [hb]) (hπ b) (fun x _ _ => (hπ x).le)
  have hn := given_sum c π hm
  refine ⟨⟨?_, fun x => (hπ x).le, fun x _ => hπ x⟩, hn, ?_⟩
  · intro x
    unfold given
    split
    · exact div_nonneg (hπ x).le hm.le
    · exact le_rfl
  · have hid : kl (given c π true) π =
        (∑ x, given c π true x) * Real.log (1 / marginal c π true) := by
      rw [kl, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : c x = true
      · have hratio : π x / marginal c π true / π x = 1 / marginal c π true := by
          have hp := (hπ x).ne'
          field_simp
        simp only [given, hx, if_true, hratio]
      · simp [given, hx]
    rw [hid, hn, one_mul]
    exact Real.log_pos ((one_lt_div hm).mpr hm')

omit [Fintype ι] [DecidableEq ι] [DecidableEq X] in
/-- If an observation specifies the component, the conditional laws on its
fibres are identical. The entire conditional divergence vanishes. -/
theorem component_refresh {I : Type*} [DecidableEq I]
    (hπ : ∀ x, 0 < π x) (c : Ω → Bool) (f : Ω → I)
    (determines : ∀ x y, f x = f y → c x = c y) :
    refresh f (given c π true) π = given c π true := by
  funext x
  let t := if c x = true then 1 / marginal c π true else 0
  have hx (y : Ω) (hy : f y = f x) : given c π true y = π y * t := by
    unfold t given
    rw [determines y x hy]
    split <;> simp [div_eq_mul_inv]
  have hm : marginal f (given c π true) (f x) = marginal f π (f x) * t := by
    unfold marginal
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun y hy => hx y (Finset.mem_filter.mp hy).2
  have hp : 0 < marginal f π (f x) :=
    Finset.sum_pos' (fun y _ => (hπ y).le)
      ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, hπ x⟩
  rw [refresh, hm, mul_div_cancel_left₀ _ hp.ne', hx x rfl]

end Conditioning

/-- The key implication in the minimal-counterexample proof.

* pins follows when every further one-site pinning has connected support.
  We only need the weaker fact that states in one fibre are connected in Ω.
* fullRegular is the local comparison on regular blocks, under the hypothesis
  that no exceptions were designated for the full set.
* diagonal charges at least one unit to each such designated exception.

The conclusion gives actual finite single-site paths between arbitrary states. -/
theorem connected_of_pins [Fintype X]
    (v : ι → Ω → X) (π : Ω → ℝ) (hπ : ∀ x, 0 < π x) (hnorm : ∑ x, π x = 1)
    (pins : ∀ i x y, v i x = v i y → Relation.ReflTransGen (Move v) x y)
    (w : Finset ι → ℝ) (b : Finset ι → ι → ℝ) (exceptional : Finset ι)
    (θ γ : ℝ) (hθ : 0 < θ) (hγ : γ < 1)
    (hw : ∀ U, 0 ≤ w U) (hb : ∀ U j, 0 ≤ b U j)
    (budget : ∀ j, ∑ U, w U * b U j ≤ γ * θ)
    (diagonal : ∀ j ∈ exceptional, 1 ≤ b Finset.univ j)
    (retention : ∀ ρ : Ω → ℝ, Supported ρ π → (∑ x, ρ x) = 1 →
      θ * kl ρ π ≤ ∑ U, w U * residual v ρ π U)
    (fullRegular : exceptional = ∅ → ∃ g : ι → ℝ,
      ∀ ρ : Ω → ℝ, Supported ρ π → (∑ x, ρ x) = 1 →
        kl ρ π ≤ ∑ j, g j * residual v ρ π {j}) :
    ∀ a d, Relation.ReflTransGen (Move v) a d := by
  classical
  intro a d
  by_contra hdis
  let c (x : Ω) := decide (Relation.ReflTransGen (Move v) a x)
  have ha : c a = true := decide_eq_true Relation.ReflTransGen.refl
  have hd : c d = false := decide_eq_false hdis
  have constant (x y : Ω) (p : Relation.ReflTransGen (Move v) x y) : c x = c y := by
    apply decide_eq_decide.mpr
    exact ⟨fun q => q.trans p,
      fun q => q.trans (Relation.ReflTransGen.symmetric (move_symm v) p)⟩
  let ρ := given c π true
  obtain ⟨hs, hn, hpos⟩ := component_competitor hπ hnorm c ha hd
  have vanish (U : Finset ι)
      (h : ∀ x y, outside v U x = outside v U y → c x = c y) :
      residual v ρ π U = 0 := by
    unfold residual ρ
    rw [component_refresh hπ c _ h, kl_self]
  have hproper (U : Finset ι) (hU : U ≠ Finset.univ) : residual v ρ π U = 0 := by
    obtain ⟨i, _, hi⟩ := Finset.exists_of_ssubset (Finset.ssubset_univ_iff.mpr hU)
    apply vanish
    intro x y he
    apply constant
    apply pins i
    simpa [outside, hi] using congrFun he i
  have hlocal (i : ι) : residual v ρ π {i} = 0 := by
    apply vanish
    intro x y he
    apply constant
    apply Relation.ReflTransGen.single
    refine ⟨i, fun j hj => ?_⟩
    simpa [outside, hj] using congrFun he j
  have hfull : θ ≤ w Finset.univ := by
    have hr := retention ρ hs hn
    rw [Finset.sum_eq_single Finset.univ, residual_full hs v (hn.trans hnorm.symm)] at hr
    · exact le_of_mul_le_mul_right hr hpos
    · intro U _ hu
      rw [hproper U hu, mul_zero]
    · simp
  have hempty : exceptional = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j hj
    have hcost : θ ≤ γ * θ := calc
      θ ≤ w Finset.univ := hfull
      _ ≤ w Finset.univ * b Finset.univ j :=
        le_mul_of_one_le_right (hw _) (diagonal j hj)
      _ ≤ ∑ U, w U * b U j :=
        Finset.single_le_sum (fun U _ => mul_nonneg (hw U) (hb U j)) (Finset.mem_univ _)
      _ ≤ γ * θ := budget j
    exact (not_lt.mpr hcost) (mul_lt_of_lt_one_left hθ hγ)
  obtain ⟨g, hg⟩ := fullRegular hempty
  have hre := hg ρ hs hn
  simp only [hlocal, mul_zero, Finset.sum_const_zero] at hre
  exact (not_le.mpr hpos) hre


/-- The part of the random restriction test needed for connectivity, recorded
separately at each pinning. The only bound on total divergence is conditional
on all tests for the full set being regular. This bound is a consequence of
the local comparison and regular block estimates in the manuscript. -/
structure ConnectivityTest (v : ι → Ω → X) where
  π : Ω → ℝ
  positive : ∀ x, 0 < π x
  norm : ∑ x, π x = 1
  w : Finset ι → ℝ
  b : Finset ι → ι → ℝ
  exceptional : Finset ι
  θ : ℝ
  γ : ℝ
  theta_pos : 0 < θ
  gamma_lt : γ < 1
  weights : ∀ U, 0 ≤ w U
  costs : ∀ U j, 0 ≤ b U j
  budget : ∀ j, ∑ U, w U * b U j ≤ γ * θ
  diagonal : ∀ j ∈ exceptional, 1 ≤ b Finset.univ j
  retention : ∀ ρ : Ω → ℝ, Supported ρ π → (∑ x, ρ x) = 1 →
    θ * kl ρ π ≤ ∑ U, w U * residual v ρ π U
  fullRegular : exceptional = ∅ → ∃ g : ι → ℝ,
    ∀ ρ : Ω → ℝ, Supported ρ π → (∑ x, ρ x) = 1 →
      kl ρ π ≤ ∑ j, g j * residual v ρ π {j}

/-- Induction over a family of pinned problems indexed by P. The compatibility
condition is purely geometric. States agreeing at i come from the same smaller
problem, whose moves remain single-site moves after the pinned coordinates are
restored. No hypothesis requires any connected support. -/
theorem all_pins_connected {P : Type*} (States Sites : P → Type*)
    [∀ p, Fintype (States p)] [∀ p, Fintype (Sites p)] [∀ p, DecidableEq (Sites p)]
    [Fintype X] (v : ∀ p, Sites p → States p → X)
    (test : ∀ p, ConnectivityTest (v p))
    (pin : ∀ p i a d, v p i a = v p i d →
      ∃ q, Fintype.card (Sites q) < Fintype.card (Sites p) ∧
        ∃ f : States q → States p, (∀ x y, Move (v q) x y → Move (v p) (f x) (f y)) ∧
          ∃ a' d', f a' = a ∧ f d' = d) :
    ∀ p a d, Relation.ReflTransGen (Move (v p)) a d := by
  intro p
  induction p using (measure (fun q => Fintype.card (Sites q))).wf.induction with
  | h p ih =>
    let t := test p
    refine connected_of_pins (v p) t.π t.positive t.norm ?_ t.w t.b t.exceptional
      t.θ t.γ t.theta_pos t.gamma_lt t.weights t.costs t.budget t.diagonal
      t.retention t.fullRegular
    intro i a d had
    obtain ⟨q, hq, f, hf, a', d', rfl, rfl⟩ := pin p i a d had
    exact Relation.ReflTransGen.lift f hf (ih q hq a' d')

end EntropyBridge
