import LiveProjection
import FullSupport
import LiveRule

/-!
# Non-vacuity of the weighted deletion rule

Every strictly positive law on the finite full product admits a recursive
deletion certificate. The proof only establishes finiteness. The resulting
coefficient may depend on the law and on the number of sites.
-/
noncomputable section
namespace Live
open Finset ChoiceLaw EntropyBridge PairProjection

variable {V A : Type} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {μ : (V → A) → ℝ} {m : ℝ}

omit [Fintype V] [DecidableEq A] in
theorem pin_valid (hp : ∀ x, 0 < μ x) (S : Finset V) (z : V → A) :
    (∀ x, 0 < pin μ S z x) ∧ (∑ x, pin μ S z x = 1) := by
  have hh : 0 < ∑ y, μ (extend S z y) :=
    sum_pos (fun _ _ => hp _) ⟨restrict S z, mem_univ _⟩
  refine ⟨fun x => div_pos (hp _) hh, ?_⟩
  unfold pin
  simp only [div_eq_mul_inv, ← sum_mul, mul_inv_cancel₀ hh.ne']

/-- The projection inequality can always be made strict in total weight.
Given finite child constants, choose a finite common parent constant. -/
theorem assemble (M : Model V A) (x : V → A)
    (r : V → ℝ) (hr : ∀ i, 0 ≤ r i) (hP : 1 < ∑ i, r i)
    (hproj : Projection μ (fun i z => z i) r)
    (D : V → A → ℝ) (hD : ∀ i a, 0 ≤ D i a)
    (child : ∀ i a, Rule m (induce M (rest i)) (restrict (rest i) x)
      (pin μ (rest i) (Function.update x i a)) (fun _ => D i a)) :
    ∃ C : ℝ, 0 ≤ C ∧ Rule m M x μ (fun _ => C) := by
  let B (i : V) := ∑ a, D i a
  have hp : 0 < (∑ i, r i) - 1 := sub_pos.mpr hP
  have hnn (i : V) : 0 ≤ r i * B i :=
    mul_nonneg (hr i) (sum_nonneg (fun a _ => hD i a))
  let C := (∑ i, r i * B i) / ((∑ i, r i) - 1)
  refine ⟨C, div_nonneg (sum_nonneg fun i _ => hnn i) hp.le, ?_⟩
  refine Rule.step M x μ (fun _ => C) r (fun i a _ => D i a) hr hP hproj
    (fun i _ => B i) ?_ ?_ (fun i _ a => child i a)
  · intro i a _
    exact single_le_sum (f := D i) (fun e _ => hD _ e) (mem_univ a)
  · intro j
    dsimp [C]
    rw [mul_div_cancel₀ _ hp.ne']
    exact sum_le_univ_sum_of_nonneg hnn

theorem build (hm : 1 ≤ m) (a : A) (k : ℕ) :
    ∀ {W : Type} [Fintype W] [DecidableEq W] (M : Model W A)
      (x : W → A) (ν : (W → A) → ℝ), Fintype.card W = k →
      (∀ y, 0 < ν y) → (∑ y, ν y = 1) →
      ∃ C : ℝ, 0 ≤ C ∧ Rule m M x ν (fun _ => C) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro W _ _ M x ν hsize hp hν
    obtain ⟨C,hC,hA⟩ := initial_bound hp hν a
    by_cases hs : (Fintype.card W : ℝ) ≤ m
    · have hC' := zero_le_one.trans hC
      exact ⟨C,hC',Rule.terminal M x ν _ hs (fun _ => hC') a hA⟩
    · have hk : 1 < (Fintype.card W : ℝ) := hm.trans_lt (lt_of_not_ge hs)
      obtain ⟨r,hr,hP,hproj⟩ := projection_weights hk hC hA
      have hh (i : W) : Fintype.card ↥(rest i) < k := by
        rw [← hsize]
        exact_mod_cast (show (Fintype.card ↥(rest i) : ℝ) < Fintype.card W by
          rw [card_rest]; linarith)
      have child (i : W) (b : A) := ih _ (hh i) (induce M (rest i))
        (restrict (rest i) x) (pin ν (rest i) (Function.update x i b)) rfl
        (pin_valid hp _ _).1 (pin_valid hp _ _).2
      choose D hD hd using child
      exact assemble M x r hr hP hproj D hD hd

theorem rule_exists [Nonempty A] (hm : 1 ≤ m) (M : Model V A) (x : V → A)
    (hp : ∀ y, 0 < μ y) (hμ : ∑ y, μ y = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ Rule m M x μ (fun _ => C) := by
  obtain ⟨a⟩ := ‹Nonempty A›
  exact build hm a _ M x μ rfl hp hμ

end Live
