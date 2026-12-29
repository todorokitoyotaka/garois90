import Std

/-! Odd-dimensional leaves in an orthogonal refinement.
The input list contains one eigenvalue from each repeated pair on the
rotation part of an averaged projection. -/
open Lean.Grind Lean.Grind.OrderedRing
namespace GaloisSplit.Refinement
attribute [local instance] Semiring.natCast

variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]

def variance (xs : List K) : K := (xs.map fun x => x * (1-x)).sum

/-- Round the trace to an integer with an explicit error bound. -/
theorem round_trace (xs : List K) (h : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ 1) :
    ∃ m : Nat, xs.sum ≤ (m : K) + 2 * variance xs ∧
      (m : K) ≤ xs.sum + 2 * variance xs := by
  induction xs with
  | nil => exact ⟨0, by simp only [variance, List.map_nil, List.sum_nil]; grind⟩
  | cons x xs ih =>
    obtain ⟨hx, hx'⟩ := h x (by simp)
    obtain ⟨m, h₁, h₂⟩ := ih (fun y hy => h y (by simp [hy]))
    have hv : variance (x :: xs) = x * (1-x) + variance xs := by
      simp [variance]
    rw [List.sum_cons, hv]
    by_cases hl : 2*x ≤ 1
    · have hp : 0 ≤ x * (1-2*x) := mul_nonneg hx (by grind)
      exact ⟨m, by grind⟩
    · have hp : 0 ≤ (1-x) * (2*x-1) := mul_nonneg (by grind) (by grind)
      exact ⟨m + 1, by grind⟩

/-- s = 2k+1, a is trace on real characters, loss includes both copies. -/
theorem odd_leaf (k : Nat) (xs : List K) (a loss : K)
    (h : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ 1) (ha : 0 ≤ a)
    (trace : 2 * (k : K) + 1 = a + 2 * xs.sum)
    (rot : 2 * variance xs ≤ loss) : 1 ≤ a + 2 * loss := by
  obtain ⟨m, h₁, h₂⟩ := round_trace xs h
  by_cases hmk : m ≤ k
  · have le : (m : K) ≤ (k : K) := natCast_le_natCast_of_le _ _ hmk
    grind
  · have le : (k : K) + 1 ≤ (m : K) := by
      simpa only [Semiring.natCast_add, Semiring.natCast_one] using
        (natCast_le_natCast_of_le (R := K) (k+1) m (by omega))
    grind

/-- Sum over the W side only. Each pair is (real trace, unnormalized loss). -/
theorem odd_level (leaves : List (K × K))
    (h : ∀ z ∈ leaves, 1 ≤ z.1 + 2 * z.2) :
    (leaves.length : K) ≤ (leaves.map Prod.fst).sum + 2 * (leaves.map Prod.snd).sum := by
  induction leaves with
  | nil => simp only [List.length_nil, List.map_nil, List.sum_nil]; grind
  | cons z zs ih =>
    have hz := h z (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    grind

/-- For fixed anticommuting J,K, each nonreal character pair has
    prescribed trace. Count the blocks whose trace is odd. -/
theorem four_lower (blocks : List (Nat × K))
    (h : ∀ z ∈ blocks, 0 ≤ z.2 ∧ ∃ xs : List K,
      (∀ x ∈ xs, 0 ≤ x ∧ x ≤ 1) ∧
      (z.1 : K) = 2 * xs.sum ∧ 2 * variance xs ≤ z.2) :
    ((blocks.filter (fun z => z.1 % 2 == 1)).length : K) ≤
      2 * (blocks.map Prod.snd).sum := by
  induction blocks with
  | nil => simp only [List.filter_nil, List.length_nil, List.map_nil, List.sum_nil]; grind
  | cons z zs ih =>
    have ht := ih (fun y hy => h y (by simp [hy]))
    obtain ⟨hn, xs, hx, he, hv⟩ := h z (by simp)
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    split
    · rename_i hodd
      have ho : z.1 % 2 = 1 := by simpa using hodd
      have heq : z.1 = z.1 / 2 + z.1 / 2 + 1 := by omega
      have tr : 2 * ((z.1 / 2 : Nat) : K) + 1 = 0 + 2 * xs.sum := by
        have e := congrArg (fun i : Nat => (i : K)) heq
        simp only [Semiring.natCast_add, Semiring.natCast_one] at e
        grind
      have bound := odd_leaf (z.1 / 2) xs 0 z.2 hx (by grind) tr hv
      rw [List.length_cons]
      grind
    · grind

end GaloisSplit.Refinement
