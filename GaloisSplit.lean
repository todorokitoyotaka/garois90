import Std

namespace GaloisSplit

variable {G V : Type _}

/-- Membership in the image of W under J. -/
def image (J : V → V) (W : V → Prop) (y : V) : Prop :=
  ∃ x, W x ∧ J x = y

def stable (ρ : G → V → V) (W : V → Prop) : Prop :=
  ∀ g x, W x → W (ρ g x)

/--
Finite-dimensional real inner-product interpretation:
* S is the predicate of being a real linear subspace;
* perp W y means that y is orthogonal to every member of W;
* J is an orthogonal complex structure commuting with the G-action.

Only bijectivity and equivariance of J are needed for this step.
The left side identifies JW with the full orthogonal complement of W.
The right side says W equals its annihilator for ω(w,x) = ⟪w,Jx⟫.
-/
theorem split_iff_invariant_lagrangian
    (S : (V → Prop) → Prop) (perp : (V → Prop) → V → Prop)
    (ρ : G → V → V) (J : V → V)
    (inj : ∀ {x y}, J x = J y → x = y)
    (surj : ∀ y, ∃ x, J x = y)
    (comm : ∀ g x, J (ρ g x) = ρ g (J x)) :
    (∃ W, S W ∧ stable ρ W ∧ stable ρ (image J W) ∧
      ∀ y, perp W y ↔ image J W y) ↔
    (∃ W, S W ∧ stable ρ W ∧ ∀ x, perp W (J x) ↔ W x) := by
  constructor
  · rintro ⟨W, hS, hW, _, hperp⟩
    refine ⟨W, hS, hW, fun x => ?_⟩
    constructor
    · intro hx
      obtain ⟨z, hz, he⟩ := (hperp (J x)).mp hx
      exact inj he ▸ hz
    · intro hx
      exact (hperp (J x)).mpr ⟨x, hx, rfl⟩
  · rintro ⟨W, hS, hW, hLag⟩
    refine ⟨W, hS, hW, ?_, ?_⟩
    · rintro g _ ⟨x, hx, rfl⟩
      exact ⟨ρ g x, hW g x hx, comm g x⟩
    · intro y
      constructor
      · intro hy
        obtain ⟨x, rfl⟩ := surj y
        exact ⟨x, (hLag x).mp hy, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact (hLag x).mpr hx

/-- The square relation alone makes J bijective when negation is involutive. -/
theorem bijective_of_square_neg [Neg V] (J : V → V)
    (negNeg : ∀ x : V, -(-x) = x) (sq : ∀ x, J (J x) = -x) :
    (∀ {x y}, J x = J y → x = y) ∧ (∀ y, ∃ x, J x = y) := by
  constructor
  · intro x y h
    have hneg := congrArg J h
    rw [sq, sq] at hneg
    have heq := congrArg Neg.neg hneg
    rwa [negNeg, negNeg] at heq
  · intro y
    exact ⟨J (-y), (sq (-y)).trans (negNeg y)⟩

/-- Every vector has a unique ordered pair of components in W and U. -/
def uniqueSum [Add V] (W U : V → Prop) : Prop :=
  ∀ v : V, ∃ w u, W w ∧ U u ∧ w + u = v ∧
    ∀ a b, W a → U b → a + b = v → a = w ∧ b = u

/-- Specialize to J² = −I, assuming the orthogonal projection theorem
    for the chosen class S of subspaces. -/
theorem orthogonal_split_iff [Neg V] [Add V]
    (S : (V → Prop) → Prop) (perp : (V → Prop) → V → Prop)
    (ρ : G → V → V) (J : V → V)
    (negNeg : ∀ x : V, -(-x) = x) (sq : ∀ x, J (J x) = -x)
    (comm : ∀ g x, J (ρ g x) = ρ g (J x))
    (projection : ∀ W, S W → uniqueSum W (perp W)) :
    (∃ W, S W ∧ stable ρ W ∧ stable ρ (image J W) ∧
      (∀ y, perp W y ↔ image J W y) ∧ uniqueSum W (image J W)) ↔
    (∃ W, S W ∧ stable ρ W ∧ ∀ x, perp W (J x) ↔ W x) := by
  obtain ⟨inj, surj⟩ := bijective_of_square_neg J negNeg sq
  have criterion := split_iff_invariant_lagrangian S perp ρ J @inj surj comm
  constructor
  · rintro ⟨W, hS, hW, hJW, hperp, _⟩
    exact criterion.mp ⟨W, hS, hW, hJW, hperp⟩
  · intro h
    obtain ⟨W, hS, hW, hJW, hperp⟩ := criterion.mpr h
    refine ⟨W, hS, hW, hJW, hperp, ?_⟩
    have heq : perp W = image J W := funext fun y => propext (hperp y)
    rw [← heq]
    exact projection W hS

/-- If J itself occurs in the action, stability forces JW ⊆ W.
    Orthogonality then forces JW = {0}, impossible for a full splitting
    on a nonzero space. Here anisotropy and the zero-vector laws are explicit. -/
theorem no_split_of_action [Zero V] [Add V]
    (perp : (V → Prop) → V → Prop) (ρ : G → V → V) (J : V → V)
    (nonzero : ∃ v : V, v ≠ 0) (addZero : ∀ v : V, v + 0 = v)
    (anisotropic : ∀ W x, W x → perp W x → x = 0)
    (inj : ∀ {x y}, J x = J y → x = y) (jZero : J 0 = 0)
    (g : G) (acts : ∀ x, ρ g x = J x) :
    ¬ ∃ W, stable ρ W ∧ (∀ y, image J W y → perp W y) ∧
      uniqueSum W (image J W) := by
  rintro ⟨W, hW, orth, decomp⟩
  have vanishes : ∀ x, W x → J x = 0 := by
    intro x hx
    have h := hW g x hx
    rw [acts] at h
    exact anisotropic W (J x) h (orth _ ⟨x, hx, rfl⟩)
  obtain ⟨v, hv⟩ := nonzero
  obtain ⟨w, _, hw, ⟨x, hx, rfl⟩, heq, _⟩ := decomp v
  have hw0 : w = 0 := inj ((vanishes w hw).trans jZero.symm)
  rw [vanishes x hx, addZero, hw0] at heq
  exact hv heq.symm

/-- A direct sum has additive dimension, and J identifies the two summands.
    The dimension argument needs only these two numerical facts. -/
theorem half_dimensions (n d₁ d₂ : Nat)
    (direct : d₁ + d₂ = 2 * n) (iso : d₁ = d₂) :
    d₁ = n ∧ d₂ = n := by
  omega

/-- For the cyclic example with generator acting by J, the four leakage
    fractions are 0, 1−q, 0, 1−q. Here q is the normalized overlap of
    the two planes. This scalar calculation uses rational inputs. -/
def cyclicGaloisLoss (q : Rat) : Rat :=
  (0 + (1 - q) + 0 + (1 - q)) / 4

/-- Minimize leakage subject to an upper bound on overlap. -/
theorem cyclic_optimum (q ε : Rat) (feasible : q ≤ ε) :
    (1 - ε) / 2 ≤ cyclicGaloisLoss q ∧
      (cyclicGaloisLoss q = (1 - ε) / 2 ↔ q = ε) := by
  unfold cyclicGaloisLoss
  grind

end GaloisSplit
