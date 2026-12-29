import Std

/-! Inverse characters for products of cyclic groups.
    The list records multiplicities. A balanced sublist contains every
    character and its inverse equally often, including self-dual labels. -/
namespace GaloisSplit.MixedOrders

variable {A : Type}

def Balanced (inv : A → A) (xs : List A) : Prop :=
  (xs.map inv).Perm xs

def MaxBalanced (inv : A → A) (xs : List A) (r : Nat) : Prop :=
  (∃ ys, ys.Sublist xs ∧ Balanced inv ys ∧ ys.length = r) ∧
  ∀ ys, ys.Sublist xs → Balanced inv ys → ys.length ≤ r

theorem full {inv : A → A} {xs : List A} (h : Balanced inv xs) :
    MaxBalanced inv xs xs.length :=
  ⟨⟨xs, .refl _, h, rfl⟩, fun _ sub _ => sub.length_le⟩

theorem none {inv : A → A} {xs : List A} (h : ∀ x ∈ xs, inv x ∉ xs) :
    MaxBalanced inv xs 0 := by
  refine ⟨⟨[], List.nil_sublist _, List.Perm.refl [], rfl⟩, ?_⟩
  intro ys sub balanced
  cases ys with
  | nil => exact Nat.le_refl 0
  | cons x rest =>
    have hx : x ∈ x :: rest := by simp
    have hi : inv x ∈ (x :: rest).map inv := List.mem_map.mpr ⟨x, hx, rfl⟩
    exact False.elim (h x (sub.subset hx) (sub.subset (balanced.mem_iff.mp hi)))

/-- Additive inverse for a character exponent represented in [0,m). -/
def dual (m x : Nat) : Nat := if x = 0 then 0 else m - x

def jointDual (m r : Nat) (x : Nat × Nat) : Nat × Nat :=
  (dual m x.1, dual r x.2)

def aligned (m r : Nat) := [(1, 1), (m - 1, r - 1), (0, 0)]
def crossed (m r : Nat) := [(1, 1), (m - 1, 0), (0, r - 1)]

theorem same_restrictions (m r : Nat) :
    (aligned m r).map Prod.fst = (crossed m r).map Prod.fst ∧
    ((aligned m r).map Prod.snd).Perm ((crossed m r).map Prod.snd) := by
  exact ⟨rfl, List.Perm.cons _ (List.Perm.swap _ _ _)⟩

private theorem dual_pair (m : Nat) (hm : 2 ≤ m) :
    dual m 1 = m - 1 ∧ dual m (m - 1) = 1 := by
  simp [dual, show m - 1 ≠ 0 by omega]
  omega

theorem restrictions_full (m r : Nat) (hm : 3 ≤ m) (hr : 3 ≤ r) :
    MaxBalanced (dual m) ((crossed m r).map Prod.fst) 3 ∧
    MaxBalanced (dual r) ((crossed m r).map Prod.snd) 3 := by
  obtain ⟨hm₁, hm₂⟩ := dual_pair m (by omega)
  obtain ⟨hr₁, hr₂⟩ := dual_pair r (by omega)
  constructor
  · apply full
    simp only [Balanced, crossed, List.map, hm₁, hm₂]
    exact List.Perm.swap _ _ _
  · apply full
    simp only [Balanced, crossed, List.map, hr₁, hr₂]
    exact (List.Perm.swap 0 (r-1) [1]).trans
      ((List.Perm.cons 0 (List.Perm.swap 1 (r-1) [])).trans (List.Perm.swap 1 0 [r-1]))

theorem aligned_full (m r : Nat) (hm : 3 ≤ m) (hr : 3 ≤ r) :
    MaxBalanced (jointDual m r) (aligned m r) 3 := by
  obtain ⟨hm₁, hm₂⟩ := dual_pair m (by omega)
  obtain ⟨hr₁, hr₂⟩ := dual_pair r (by omega)
  apply full
  simp only [Balanced, aligned, List.map, jointDual, hm₁, hm₂, hr₁, hr₂]
  exact List.Perm.swap _ _ _

theorem crossed_none (m r : Nat) (hm : 3 ≤ m) (hr : 3 ≤ r) :
    MaxBalanced (jointDual m r) (crossed m r) 0 := by
  apply none
  intro x hx
  simp [crossed] at hx
  rcases hx with rfl | rfl | rfl <;> simp [crossed, jointDual, dual] <;> grind

/-- A smaller example where the first cyclic factor has order two. -/
theorem two_by_three :
    MaxBalanced (dual 2) [0, 1] 2 ∧
    MaxBalanced (dual 3) [1, 2] 2 ∧
    MaxBalanced (jointDual 2 3) [(0, 1), (1, 2)] 0 := by
  refine ⟨full ?_, full ?_, none ?_⟩
  · exact List.Perm.refl _
  · exact List.Perm.swap _ _ _
  · intro x hx
    simp at hx
    rcases hx with rfl | rfl <;> decide

end GaloisSplit.MixedOrders
