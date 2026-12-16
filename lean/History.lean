import Observation

/-! History-wise tests and their conversion to expected one-symbol bounds.
A schedule records the set J just before revealing each other free block.
It is fixed before the values of the pins are sampled. -/
noncomputable section
namespace Block
open EntropyBridge Finset LocalComparison Reveal

variable {Ω B A : Type*} [Fintype Ω] [Fintype B] [DecidableEq B] [DecidableEq A]
    {π ρ : Ω → ℝ} {v : B → Ω → A} {U : Finset B} {i : B}

/-- The telescoping identity defining a chain in the subset lattice.
It is entirely combinatorial and has no distributional inputs. -/
structure Order (U : Finset B) (i : B) where
  J : B → Finset B
  subset : ∀ j ∈ U.erase i, J j ⊆ U
  present : ∀ j ∈ U.erase i, j ∈ J j
  target : ∀ j ∈ U.erase i, i ∈ J j
  path : ∀ F : Finset B → ℝ, F {i} - F U =
    ∑ j ∈ U.erase i, (F ((J j).erase j) - F (J j))

def diff (v : B → Ω → A) (π : Ω → ℝ) (L : Finset B) (i j : B)
    (c : (B → Option A) → ℝ) (x : Ω) (a b : A) : ℝ :=
  if 0 < prob v π L j x b then
    after v π L i j x a b - c (outside v L x) else 0

def gap (v : B → Ω → A) (ρ π : Ω → ℝ) (L : Finset B) (j : B) (x : Ω) (b : A) :=
  hell (prob v ρ L j x b) (prob v π L j x b)

def updated (v : B → Ω → A) (ρ π : Ω → ℝ) (i : B) :=
  refresh (outside v {i}) ρ π

theorem p_support (h : Supported ρ π) (v : B → Ω → A) (L : Finset B) (j : B) (x : Ω) :
    Supported (prob v ρ L j x) (prob v π L j x) :=
  (h.given (outside v L) (outside v L x)).map (v j)

variable [Fintype A]

theorem increment_pin (h : Supported ρ π) (v : B → Ω → A)
    (i j : B) (a : A) (L : Finset B) (hl : L ⊆ U)
    (y : B → Option A) (c : (B → Option A) → ℝ) :
    let τ := given (outside v U) ρ y
    (∑ x, τ x * prob v π (L.erase j) i x a) - (∑ x, τ x * prob v π L i x a) =
      ∑ x, τ x * ∑ b, (prob v ρ L j x b - prob v π L j x b) * diff v π L i j c x a b := by
  intro τ
  have hh : Supported τ π := ⟨(h.given _ y).left, h.right,
    fun x hx => h.support x (given_positive _ h.left hx).2⟩
  have he := increment hh (fun x => if v i x = a then 1 else 0) (outside v L) (v j) c
  simp_rw [predict_symbol] at he
  rw [marginal_test] at he
  simp_rw [after_obs]
  refine he.trans (sum_congr rfl fun x _ => ?_)
  rcases (hh.left x).eq_or_lt with hz | hx
  · simp [← hz]
  apply congrArg (fun z => τ x * z)
  refine sum_congr rfl fun b _ => ?_
  have hn : given (outside v L) τ (outside v L x) = given (outside v L) ρ (outside v L x) :=
    nested _ _ (refine_obs v hl) h.left hx
  rw [hn]
  change (prob v ρ L j x b - prob v π L j x b) *
      (after v π L i j x a b - c (outside v L x)) = _
  unfold diff
  split
  · rfl
  · next hz =>
      have hp := p_support h v L j x
      have v0 := le_antisymm (not_lt.mp hz) (hp.right b)
      have u0 := le_antisymm (not_lt.mp (fun e => hz (hp.support b e))) (hp.left b)
      simp [u0,v0]

def changeAt (v : B → Ω → A) (π : Ω → ℝ) (o : Order U i)
    (c : A → B → (B → Option A) → ℝ) (a : A) (j : B) (x : Ω) (b : A) :=
  |diff v π (o.J j) i j (c a j) x a b|

/-- The row test is imposed pointwise, for the reference distribution only. -/
def Row (v : B → Ω → A) (π : Ω → ℝ) (o : Order U i)
    (c : A → B → (B → Option A) → ℝ) (a : A) (w : ℝ) : Prop :=
  ∀ x, 0 < π x → (∑ j ∈ U.erase i, ∑ b, changeAt v π o c a j x b *
    prob v π (o.J j) j x b) ≤ w * prob v π U i x a

theorem on_fibre (h : Supported ρ π) (v : B → Ω → A) (hi : i ∈ U) (o : Order U i)
    (c : A → B → (B → Option A) → ℝ) (a : A) {w : ℝ} (hw : 0 ≤ w)
    (row : Row v π o c a w) (x : Ω) (hx : 0 < ρ x) :
    let τ := given (outside v U) ρ (outside v U x)
    hell (prob v (updated v ρ π i) U i x a) (prob v π U i x a) ≤
      (2+16*w) * ∑ z, τ z * ∑ j ∈ U.erase i, ∑ b,
        changeAt v π o c a j z b * gap v ρ π (o.J j) j z b := by
  intro τ
  have ht : Supported τ π := ⟨(h.given _ _).left, h.right,
    fun z hz => h.support z (given_positive _ h.left hz).2⟩
  have hm := hx.trans_le (below (outside v U) h.left x)
  have he (z : Ω) (hz : 0 < τ z) : prob v π U i z a = prob v π U i x a := by
    unfold prob
    rw [(given_positive _ h.left hz).1]
  have hs := given_sum _ _ hm
  let W := fun t : Ω × B × A => τ t.1 * changeAt v π o c a t.2.1 t.1 t.2.2
  let p := fun t : Ω × B × A => prob v ρ (o.J t.2.1) t.2.1 t.1 t.2.2
  let q := fun t : Ω × B × A => prob v π (o.J t.2.1) t.2.1 t.1 t.2.2
  let S : Finset (Ω × B × A) := univ ×ˢ (U.erase i ×ˢ univ)
  have row' : ∑ t ∈ S, W t * q t ≤ w * prob v π U i x a := by
    simp only [S, W, q, sum_product, mul_assoc, ← mul_sum]
    calc
      _ ≤ ∑ z, τ z * (w * prob v π U i x a) := by
        apply sum_le_sum
        intro z _
        rcases (ht.left z).eq_or_lt with hz | hz
        · simp [← hz]
        · rw [← he z hz]
          exact mul_le_mul_of_nonneg_left (row z (ht.support z hz)) hz.le
      _ = _ := by rw [← sum_mul]; change (∑ z, τ z) * _ = _; rw [show (∑ z, τ z) = 1 from hs, one_mul]
  have tel : |prob v (updated v ρ π i) U i x a - prob v π U i x a| ≤
      ∑ t ∈ S, W t * |p t - q t| := by
    unfold updated
    rw [refresh_prob h v U i hi,
      ← weighted_const _ h.left hm (fun z => prob v π U i z a) _ he,
      o.path (fun L => ∑ z, τ z * prob v π L i z a)]
    simp only [S, W, p, q, sum_product]
    rw [sum_comm (s := univ) (t := U.erase i)]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
    rw [increment_pin h v i j a _ (o.subset j hj) _ (c a j)]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => ?_)
    rw [abs_mul, abs_of_nonneg (ht.left z)]
    refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (ht.left z)).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun b _ => ?_
    rw [abs_mul, mul_assoc, mul_comm |prob v ρ _ _ _ _ - _|]
    exact le_rfl
  have hp := p_support (h.refresh_left (outside v {i})) v U i x
  have hh := transfer S W p q (hp.left a) (hp.right a) hw
    (fun t => mul_nonneg (ht.left _) (abs_nonneg _))
    (fun t => (p_support h v _ _ _).left _) (fun t => (p_support h v _ _ _).right _) row' tel
  simpa only [S, W, p, q, sum_product, mul_assoc, ← mul_sum, gap, updated] using hh

def response (v : B → Ω → A) (ρ π : Ω → ℝ) (U : Finset B) (i : B) (a : A) :=
  ∑ x, ρ x * hell (prob v (updated v ρ π i) U i x a) (prob v π U i x a)

/-- Average over the original pins only after the fibre estimate. -/
theorem symbol_response (h : Supported ρ π) (v : B → Ω → A) (hi : i ∈ U) (o : Order U i)
    (c : A → B → (B → Option A) → ℝ) (a : A) {w : ℝ} (hw : 0 ≤ w)
    (row : Row v π o c a w) :
    response v ρ π U i a ≤ (2+16*w) * ∑ j ∈ U.erase i, ∑ x, ρ x *
      ∑ b, changeAt v π o c a j x b * gap v ρ π (o.J j) j x b := by
  let Z (x : Ω) := ∑ j ∈ U.erase i, ∑ b,
    changeAt v π o c a j x b * gap v ρ π (o.J j) j x b
  have hz : ∑ j ∈ U.erase i, ∑ x, ρ x *
      ∑ b, changeAt v π o c a j x b * gap v ρ π (o.J j) j x b =
      ∑ x, ρ x * Z x := by
    rw [sum_comm]
    simp only [Z, mul_sum]
  rw [hz, ← average (outside v U) h.left Z, marginal_test _ _ (fun y =>
    ∑ z, given (outside v U) ρ y z * Z z), mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [mul_left_comm]
  rcases (h.left x).eq_or_lt with h0 | hx
  · rw [← h0, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left (on_fibre h v hi o c a hw row x hx) hx.le

end Block
