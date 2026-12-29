import Std

/-! The Reynolds formula in an orthonormal basis adapted to W ⊕ JW.
    All sums are finite. The scalar type is an ordered field in the
    optimization theorem, and a field for the matrix identities. -/

open Lean.Grind

namespace GaloisSplit.Reynolds

variable {K I G A B : Type} [Field K]

def total (xs : List A) (f : A → K) : K :=
  match xs with
  | [] => 0
  | x :: rest => f x + total rest f

private theorem total_congr (xs : List A) {f g : A → K} (h : ∀ x, f x = g x) :
    total xs f = total xs g := by rw [funext h]

private theorem total_add (xs : List A) (f g : A → K) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => simp only [total]; grind
  | cons x xs ih => simp only [total, ih]; grind

private theorem total_scale (xs : List A) (a : K) (f : A → K) :
    total xs (fun x => a * f x) = a * total xs f := by
  induction xs with
  | nil => simp only [total]; grind
  | cons x xs ih => simp only [total, ih]; grind

private theorem total_swap (xs : List A) (ys : List B) (f : A → B → K) :
    total xs (fun x => total ys (f x)) = total ys (fun y => total xs (fun x => f x y)) := by
  induction xs with
  | nil =>
    simp only [total]
    induction ys with
    | nil => rfl
    | cons y ys ih => simp only [total]; grind
  | cons x xs ih => simp only [total, total_add, ih]

private theorem total_reindex (xs : List A) (p : A → A) (hp : (xs.map p).Perm xs)
    (f : A → K) : total xs (fun x => f (p x)) = total xs f := by
  have perm {us vs : List A} (h : us.Perm vs) : total us f = total vs f := by
    induction h with
    | nil => rfl
    | cons _ _ ih => simp only [total, ih]
    | swap => simp only [total]; grind
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  refine Eq.trans ?_ (perm hp)
  clear hp
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map, total, ih]

abbrev Matrix (I K : Type) := I → I → K

/-- Frobenius inner product. -/
def pair (coords : List I) (X Y : Matrix I K) : K :=
  total coords fun i => total coords fun j => X i j * Y i j

private theorem pair_symm (is : List I) (X Y : Matrix I K) :
    pair is X Y = pair is Y X := by
  apply total_congr
  intro i
  apply total_congr
  intro j
  grind

private theorem pair_sum (is : List I) (xs : List A) (w : A → K)
    (M : A → Matrix I K) (X : Matrix I K) :
    pair is X (fun i j => total xs fun a => w a * M a i j) =
      total xs (fun a => w a * pair is X (M a)) := by
  unfold pair
  simp only [← total_scale]
  rw [total_swap xs is]
  apply total_congr
  intro i
  rw [total_swap xs is]
  apply total_congr
  intro j
  apply total_congr
  intro a
  grind

private def outer (u : I → K) : Matrix I K := fun i j => u i * u j

private theorem pair_outer (is : List I) (u v : I → K) :
    pair is (outer u) (outer v) = (total is fun i => u i * v i)^2 := by
  let t := total is fun i => u i * v i
  calc
    _ = total is (fun i => t * (u i * v i)) := by
      apply total_congr
      intro i
      rw [show t * (u i * v i) = (u i * v i) * t by grind]
      unfold t
      rw [← total_scale]
      apply total_congr
      intro j
      unfold outer
      grind
    _ = _ := by rw [total_scale]; unfold t; grind

/-- Matrix coefficients in a basis adapted to the split. For a finite group
    use all its elements, weight 1/|G|, and relative g h = g⁻¹h.
    The two column identities express orthogonality and U_gᵀ U_h = U_{g⁻¹h}.
    The theorem also holds for unequal block sizes if the total size is 2n. -/
structure Frame (I G K : Type) [Field K] (n : K) where
  coords : List I
  elements : List G
  side : I → Bool
  U : G → Matrix I K
  weight : K
  relative : G → G → G
  mass : total elements (fun _ => weight) = 1
  dimension : total coords (fun _ => (1 : K)) = 2 * n
  unitCol : ∀ g j, (total coords fun i => (U g i j)^2) = 1
  product : ∀ g h k l,
    (total coords fun i => U g i k * U h i l) = U (relative g h) k l
  translate : ∀ g, (elements.map (relative g)).Perm elements

namespace Frame

variable {n : K} (F : Frame I G K n)

def mean (f : G → K) : K := total F.elements fun g => F.weight * f g

theorem mean_const (a : K) : F.mean (fun _ => a) = a := by
  calc
    _ = total F.elements (fun _ => a * F.weight) := by
      apply total_congr
      intro g
      grind
    _ = _ := by rw [total_scale, F.mass]; grind

/-- The diagonal of the reflection C = 2P − I. -/
def sign (i : I) : K := if F.side i then 1 else -1

/-- U_g C U_gᵀ as a sum of signed rank-one matrices. -/
def conjugate (g : G) : Matrix I K :=
  fun i j => total F.coords fun k => F.sign k * outer (fun r => F.U g r k) i j

def reynolds : Matrix I K := fun i j => F.mean fun g => F.conjugate g i j

def retained : K := pair F.coords F.reynolds F.reynolds

/-- Sum of squared entries of the two off-diagonal blocks. -/
def offBlock (g : G) : K :=
  total F.coords fun j => total F.coords fun i =>
    if F.side i = F.side j then 0 else (F.U g i j)^2

def loss : K := F.mean F.offBlock / (2 * n)

private def correlation (g : G) : K :=
  total F.coords fun k => F.sign k * total F.coords fun l =>
    F.sign l * (F.U g k l)^2

private theorem orbit_pair (g h : G) :
    pair F.coords (F.conjugate g) (F.conjugate h) = F.correlation (F.relative g h) := by
  rw [pair_symm]
  unfold conjugate correlation
  rw [pair_sum]
  apply total_congr
  intro k
  rw [pair_symm, pair_sum]
  simp only [pair_outer, F.product]

/-- Left translation makes every row of the orbit Gram matrix have
    the same average. This yields the squared norm of the mean. -/
private theorem retained_eq : F.retained = F.mean F.correlation := by
  have row (g : G) : pair F.coords (F.conjugate g) F.reynolds = F.mean F.correlation := by
    unfold reynolds mean
    rw [pair_sum]
    simp only [orbit_pair]
    exact total_reindex F.elements (F.relative g) (F.translate g)
      (fun h => F.weight * F.correlation h)
  unfold retained
  change pair F.coords F.reynolds
    (fun i j => total F.elements fun g => F.weight * F.conjugate g i j) = _
  rw [pair_sum]
  have col (g : G) : pair F.coords F.reynolds (F.conjugate g) = F.mean F.correlation :=
    (pair_symm _ _ _).trans (row g)
  simp only [col]
  exact F.mean_const _

private theorem block_balance (g : G) :
    F.correlation g + 2 * F.offBlock g = 2 * n := by
  unfold correlation offBlock
  rw [total_swap F.coords F.coords (fun j i =>
    if F.side i = F.side j then (0 : K) else (F.U g i j)^2)]
  have size : (total F.coords fun i => total F.coords fun j => (F.U g i j)^2) = 2*n := by
    rw [total_swap F.coords F.coords (fun i j => (F.U g i j)^2)]
    simp only [F.unitCol, F.dimension]
  rw [← size, ← total_scale, ← total_add]
  apply total_congr
  intro i
  rw [← total_scale, ← total_scale, ← total_add]
  apply total_congr
  intro j
  unfold sign
  cases F.side i <;> cases F.side j <;> grind

theorem balance : F.retained + 2 * F.mean F.offBlock = 2 * n := by
  rw [retained_eq, ← F.mean_const (2 * n)]
  unfold mean
  rw [← total_scale, ← total_add]
  apply total_congr
  intro g
  have h := F.block_balance g
  grind


variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

/-- Leakage of a fixed decomposition, in terms of the Reynolds average. -/
theorem loss_formula (hn : 0 < n) :
    F.loss = 1 / 2 - F.retained / (4 * n) := by
  unfold loss
  have h := F.balance
  grind

private theorem loss_scaled (hn : 0 < n) :
    4 * n * F.loss = 2 * n - F.retained := by
  unfold loss
  have h := F.balance
  grind

theorem loss_zero_iff (hn : 0 < n) : F.loss = 0 ↔ F.retained = 2 * n := by
  have h := F.loss_scaled hn
  have hf := F.loss_formula hn
  grind

theorem loss_half_iff (hn : 0 < n) : F.loss = 1 / 2 ↔ F.retained = 0 := by
  have h := F.loss_formula hn
  have hs := F.loss_scaled hn
  grind

private theorem scale_le (c x y : K) (hc : 0 < c) : c * x ≤ c * y ↔ x ≤ y := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hxy
    have hyx : y < x := by grind
    have := OrderedRing.mul_lt_mul_of_pos_left hyx hc
    grind
  · intro h
    exact OrderedRing.mul_le_mul_of_nonneg_left h (by grind)

theorem loss_le_iff (D : Frame I G K n) (hn : 0 < n) :
    F.loss ≤ D.loss ↔ D.retained ≤ F.retained := by
  rw [← scale_le (4 * n) _ _ (by grind), F.loss_scaled hn, D.loss_scaled hn]
  grind

/-- The same candidate attains both extrema. The feasible family can
    impose additional conditions, such as CJ = −JC, on its frames. -/
theorem minimizer_iff_maximizer (family : A → Frame I G K n) (x : A) (hn : 0 < n) :
    (∀ y, (family x).loss ≤ (family y).loss) ↔
      (∀ y, (family y).retained ≤ (family x).retained) := by
  simp only [loss_le_iff _ _ hn]

/-- Given an attained maximum M, exhibit a minimizer and its value. -/
theorem optimum (family : A → Frame I G K n) (hn : 0 < n) (M : K)
    (maximum : ∃ x, (family x).retained = M ∧ ∀ y, (family y).retained ≤ M) :
    ∃ x, (family x).loss = 1 / 2 - M / (4 * n) ∧
      ∀ y, (family x).loss ≤ (family y).loss := by
  obtain ⟨x, hx, upper⟩ := maximum
  refine ⟨x, ?_, (minimizer_iff_maximizer family x hn).mpr ?_⟩
  · rw [(family x).loss_formula hn, hx]
  · rw [hx]
    exact upper

private theorem total_nonneg (xs : List A) (f : A → K) (h : ∀ x, 0 ≤ f x) :
    0 ≤ total xs f := by
  induction xs with
  | nil => simp only [total]; grind
  | cons x xs ih =>
    rw [total]
    have := h x
    grind

theorem loss_bounds (hn : 0 < n) (hw : 0 ≤ F.weight) :
    0 ≤ F.loss ∧ F.loss ≤ 1 / 2 := by
  have hnorm : 0 ≤ F.retained := by
    apply total_nonneg
    intro i
    apply total_nonneg
    intro j
    have := OrderedRing.sq_nonneg (a := F.reynolds i j)
    grind
  have hblocks : 0 ≤ F.mean F.offBlock := by
    apply total_nonneg
    intro g
    apply OrderedRing.mul_nonneg hw
    apply total_nonneg
    intro j
    apply total_nonneg
    intro i
    split
    · grind
    · exact OrderedRing.sq_nonneg
  have hp : 0 < 4 * n := by grind
  have h := F.balance
  rw [← scale_le _ 0 F.loss hp, ← scale_le _ F.loss (1 / 2) hp, F.loss_scaled hn]
  grind

end Frame

namespace CyclicFour

/- The two coordinate planes rotate by the same quarter turn. The choice
   of sides records the split, while the representation remains fixed. -/
private def rotation (g i j : Fin 4) : Rat :=
  if i.val / 2 ≠ j.val / 2 then 0
  else
    match g.val with
    | 0 => if i = j then 1 else 0
    | 1 => if i = j then 0 else if i < j then -1 else 1
    | 2 => if i = j then -1 else 0
    | _ => if i = j then 0 else if i < j then 1 else -1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
def frame (side : Fin 4 → Bool) : Frame (Fin 4) (Fin 4) Rat 2 where
  coords := [0, 1, 2, 3]
  elements := [0, 1, 2, 3]
  side := side
  U := rotation
  weight := 1 / 4
  relative := fun g h => h - g
  mass := by decide +kernel
  dimension := by decide +kernel
  unitCol := by decide +kernel
  product := by decide +kernel
  translate := by decide +kernel

/-- W = span(e₁,e₃), JW = span(e₂,e₄) for J = diag(R,R). -/
theorem alternating : (frame (fun i => i.val % 2 == 0)).loss = 1 / 2 ∧
    (frame (fun i => i.val % 2 == 0)).retained = 0 := by
  let F := frame (fun i => i.val % 2 == 0)
  have h : F.loss = 1 / 2 := by decide +kernel +revert
  have eq := F.loss_formula (by decide)
  exact ⟨h, show F.retained = 0 by grind⟩

/-- W = span(e₁,e₂), JW = span(e₃,e₄) for J(x,y) = (−y,x). -/
theorem consecutive : (frame (fun i => i.val < 2)).loss = 0 ∧
    (frame (fun i => i.val < 2)).retained = 4 := by
  let F := frame (fun i => i.val < 2)
  have h : F.loss = 0 := by decide +kernel +revert
  have eq := F.loss_formula (by decide)
  exact ⟨h, show F.retained = 4 by grind⟩

end CyclicFour
end GaloisSplit.Reynolds
