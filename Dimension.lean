import Std

/-! Sharp l¹ minima after the Chinese remainder decomposition.
Each axis is a list of labels for the top digit. A reflected odd axis has
one fixed label (0) and pairs ±i. The order-two axis is eliminated separately.
The functions below are extended by zero outside their finite support. -/
namespace GaloisSplit.Dimension

abbrev Axis := List Int
abbrev Shape := List Axis
abbrev Vec := List Int → Int

def zero : Vec := fun _ => 0
def row (f : Vec) (i : Int) : Vec := fun w => f (i :: w)
def opposite (f : Vec) : Vec := fun w => -f w
def reversePoint (w : List Int) := w.map (fun x => -x)
def Sym (odd : Bool) (f : Vec) : Prop :=
  ∀ w, f (reversePoint w) = if odd then -f w else f w

def mass : Shape → Vec → Nat
  | [], f => (f []).natAbs
  | a :: s, f => (a.map fun i => mass s (row f i)).sum

/-- Zero sum along each coordinate, including on the boundary. -/
def Lines : Shape → Vec → Prop
  | [], f => ∀ w, f w = f []
  | a :: s, f => f [] = 0 ∧
      (∀ i, i ∉ a → row f i = zero) ∧
      (∀ i ∈ a, Lines s (row f i)) ∧
      ∀ w, (a.map fun i => row f i w).sum = 0

theorem zero_lines (s : Shape) : Lines s zero := by
  induction s with
  | nil => exact fun _ => rfl
  | cons a s ih =>
    refine ⟨rfl, fun _ _ => rfl, fun _ _ => ih, fun w => ?_⟩
    induction a with
    | nil => rfl
    | cons i a h => rw [List.map_cons, List.sum_cons, h]; rfl

theorem zero_mass (s : Shape) : mass s zero = 0 := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    rw [mass]
    induction a with
    | nil => rfl
    | cons i a h =>
      have hi : row zero i = zero := rfl
      simp only [List.map, List.sum_cons, hi, ih, h, Nat.add_zero]

theorem opposite_mass (s : Shape) (f : Vec) : mass s (opposite f) = mass s f := by
  induction s generalizing f with
  | nil => simp [mass, opposite]
  | cons a s ih =>
    have hi (i : Int) : row (opposite f) i = opposite (row f i) := rfl
    simp only [mass, hi, ih]

theorem opposite_lines {s : Shape} {f : Vec} (h : Lines s f) : Lines s (opposite f) := by
  induction s generalizing f with
  | nil => exact fun w => congrArg Neg.neg (h w)
  | cons a s ih =>
    obtain ⟨h0, ho, hl, hs⟩ := h
    have hi (i : Int) : row (opposite f) i = opposite (row f i) := rfl
    refine ⟨by simp [opposite, h0], ?_, fun i hmem => ih (hl i hmem), ?_⟩
    · intro i hout
      rw [hi, ho i hout]
      funext w
      simp [opposite, zero]
    · intro w
      have negSum (xs : List Int) :
          (xs.map fun i => row (opposite f) i w).sum = -(xs.map fun i => row f i w).sum := by
        induction xs with
        | nil => rfl
        | cons i xs hx =>
          rw [List.map_cons, List.sum_cons, hx, hi, List.map_cons, List.sum_cons]
          unfold opposite
          omega
      rw [negSum, hs]
      decide

private theorem stripZeros {s : Shape} {a : Axis} {f : Vec}
    (h : Lines (a :: s) f) (hn : f ≠ zero) :
    ∃ xs : List Int, xs ≠ [] ∧
      (∀ i, i ∈ xs ↔ row f i ≠ zero) ∧
      (∀ i ∈ xs, Lines s (row f i)) ∧
      mass (a :: s) f = (xs.map fun i => mass s (row f i)).sum ∧
      ∀ w, (xs.map fun i => row f i w).sum = 0 := by
  classical
  obtain ⟨h0, ho, hl, hs⟩ := h
  let keep := fun i => decide (row f i ≠ zero)
  have mem (i : Int) : i ∈ a.filter keep ↔ row f i ≠ zero := by
    simp only [List.mem_filter, keep, decide_eq_true_eq]
    grind
  refine ⟨a.filter keep, ?_, mem, fun i hi => hl i (List.mem_filter.mp hi).1, ?_, ?_⟩
  · intro he
    apply hn
    funext w
    cases w with
    | nil => exact h0
    | cons i w =>
      have hr : row f i = zero := by
        have := mem i
        rw [he] at this
        simpa using this.symm
      exact congrFun hr w
  · rw [mass]
    clear ho hl hs mem
    induction a with
    | nil => rfl
    | cons i a ih =>
      by_cases he : row f i = zero
      · rw [List.filter_cons_of_neg (by simp [keep, he])]
        simp only [List.map_cons, List.sum_cons, he, zero_mass, Nat.zero_add, ih]
      · rw [List.filter_cons_of_pos (by simp [keep, he])]
        simp only [List.map_cons, List.sum_cons, ih]
  · intro w
    rw [← hs w]
    clear ho hl hs mem
    induction a with
    | nil => rfl
    | cons i a ih =>
      by_cases he : row f i = zero
      · rw [List.filter_cons_of_neg (by simp [keep, he])]
        simp only [List.map_cons, List.sum_cons, he, zero, Int.zero_add, ih]
      · rw [List.filter_cons_of_pos (by simp [keep, he])]
        simp only [List.map_cons, List.sum_cons, ih]

def cubeSign : Shape → Bool
  | [] => false
  | _ :: s => !cubeSign s

private theorem row_pair {f : Vec} {i j : Int}
    (hs : ∀ w, ([i,j].map fun r => row f r w).sum = 0) :
    row f j = opposite (row f i) := by
  funext w
  have := hs w
  simp only [List.map, List.sum_cons, List.sum_nil] at this
  unfold opposite
  omega

private theorem flip_pair {f : Vec} {i j : Int} {b : Bool}
    (hf : Sym b f) (hm : ∀ r, r ∈ [i,j] ↔ row f r ≠ zero)
    (hp : row f j = opposite (row f i)) :
    Sym (!b) (row f i) := by
  have hne (r : Int) (hr : r ∈ [i,j]) : -r ∈ [i,j] := by
    apply (hm _).mpr
    intro he
    apply (hm _).mp hr
    funext w
    have hw := hf (r :: w)
    change row f (-r) (reversePoint w) = if b then -row f r w else row f r w at hw
    rw [he] at hw
    change row f r w = 0
    cases b <;> simp [zero] at hw <;> omega
  have hij : i ≠ j := by
    intro e
    subst j
    apply (hm i).mp (by simp)
    funext w
    have := congrFun hp w
    unfold opposite at this
    change row f i w = 0
    omega
  have hi := hne i (by simp)
  have hj := hne j (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi hj
  have he : -i = j := by omega
  intro w
  have hw := hf (i :: w)
  change row f (-i) (reversePoint w) = if b then -row f i w else row f i w at hw
  rw [he, hp] at hw
  unfold opposite at hw
  cases b <;> simp at hw ⊢ <;> omega

/-- The ordinary cube bound and the stronger bound in the opposite
    inversion eigenspace. Both allow arbitrary integer multiplicities. -/
theorem lower {s : Shape} {f : Vec} (h : Lines s f) (hn : f ≠ zero) :
    2^s.length ≤ mass s f ∧
    (Sym (!cubeSign s) f → 3 * 2^s.length ≤ 2 * mass s f) := by
  induction s generalizing f with
  | nil =>
    have nz : f [] ≠ 0 := by
      intro he
      exact hn (funext fun w => (h w).trans he)
    simp only [List.length_nil, Nat.pow_zero, mass]
    refine ⟨by omega, fun hs => ?_⟩
    have eq : f [] = -f [] := hs []
    omega
  | cons a s ih =>
    obtain ⟨xs, hxs, hm, hl, hw, hs⟩ := stripZeros h hn
    have base (i : Int) (hi : i ∈ xs) := (ih (hl i hi) ((hm i).mp hi)).1
    rw [hw, List.length_cons, Nat.pow_succ, cubeSign, Bool.not_not]
    match xs with
    | [] => exact False.elim (hxs rfl)
    | [i] =>
      apply False.elim
      apply (hm i).mp (by simp)
      funext w
      simpa [zero] using hs w
    | [i,j] =>
      have hp := row_pair hs
      have hi := ih (hl i (by simp)) ((hm i).mp (by simp))
      simp only [List.map, List.sum_cons, List.sum_nil, hp, opposite_mass]
      refine ⟨by omega, fun sym => ?_⟩
      have flip := flip_pair sym hm hp
      have := hi.2 flip
      omega
    | i :: j :: k :: rest =>
      have bi := base i (by simp)
      have bj := base j (by simp)
      have bk := base k (by simp)
      simp only [List.map_cons, List.sum_cons]
      omega

private theorem even_sum (xs : List Int) :
    ((xs.map Int.natAbs).sum : Int) % 2 = xs.sum % 2 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, List.sum_cons, Int.natCast_add]
    omega

theorem even_axis {a : Axis} {f : Vec} (h : Lines [a] f) (hn : f ≠ zero)
    (he : Sym false f) : 4 ≤ mass [a] f := by
  have lo : 3 * 2^1 ≤ 2 * mass [a] f := (lower h hn).2 he
  have parity := even_sum (a.map fun i => row f i [])
  rw [h.2.2.2 [], List.map_map] at parity
  change (mass [a] f : Int) % 2 = 0 at parity
  omega

/- Witnesses on arbitrary odd axes. Zero and a pair ±1 are always present.
   Further pairs are unused, so only their absence from {0,1,-1} matters. -/
def extra (a : Axis) := a.filter (fun i => decide (i < -1 ∨ 1 < i))
def axis (a : Axis) : Axis := 1 :: -1 :: 0 :: extra a
def grid (s : Shape) : Shape := s.map axis

def triple (x y z : Vec) : Vec
  | [] => 0
  | i :: w => if i = 1 then x w else if i = -1 then y w else if i = 0 then z w else 0

private theorem outside {i : Int} (h : i < -1 ∨ 1 < i) (x y z : Vec) :
    row (triple x y z) i = zero := by
  funext w
  simp only [row, triple, zero]
  split <;> grind

private theorem triple_lines {s : Shape} (a : Axis) {x y z : Vec}
    (hx : Lines s x) (hy : Lines s y) (hz : Lines s z)
    (hs : ∀ w, x w + (y w + z w) = 0) :
    Lines (axis a :: s) (triple x y z) := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro i hi
    apply outside
    simp [axis] at hi
    omega
  · intro i hi
    simp only [axis, List.mem_cons] at hi
    rcases hi with rfl | rfl | rfl | h
    · exact hx
    · exact hy
    · exact hz
    · have far : i < -1 ∨ 1 < i := by simpa [extra] using (List.mem_filter.mp h).2
      rw [outside far]
      exact zero_lines s
  · intro w
    have tail (l : Axis) : ((extra l).map fun i => row (triple x y z) i w).sum = 0 := by
      induction l with
      | nil => rfl
      | cons i l ih =>
        by_cases h : i < -1 ∨ 1 < i
        · have he : extra (i :: l) = i :: extra l := List.filter_cons_of_pos (by simp [h])
          rw [he, List.map_cons, List.sum_cons, ih, outside h]
          rfl
        · have he : extra (i :: l) = extra l := List.filter_cons_of_neg (by simp [h])
          rw [he, ih]
    simp only [axis, List.map_cons, List.sum_cons, tail, Int.add_zero]
    exact hs w

private theorem triple_mass (s : Shape) (a : Axis) (x y z : Vec) :
    mass (axis a :: s) (triple x y z) = mass s x + (mass s y + mass s z) := by
  have tail (l : Axis) :
      ((extra l).map fun i => mass s (row (triple x y z) i)).sum = 0 := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      by_cases h : i < -1 ∨ 1 < i
      · have he : extra (i :: l) = i :: extra l := List.filter_cons_of_pos (by simp [h])
        rw [he, List.map_cons, List.sum_cons, ih, outside h, zero_mass]
      · have he : extra (i :: l) = extra l := List.filter_cons_of_neg (by simp [h])
        rw [he, ih]
  rw [mass]
  simp only [axis, List.map_cons, List.sum_cons, tail, Nat.add_zero]
  rfl

private theorem triple_sym {x y z : Vec} {b : Bool}
    (hx : ∀ w, y (reversePoint w) = if b then -x w else x w)
    (hy : ∀ w, x (reversePoint w) = if b then -y w else y w)
    (hz : Sym b z) : Sym b (triple x y z) := by
  intro w
  cases w with
  | nil => cases b <;> rfl
  | cons i w =>
    change (if -i = 1 then x (reversePoint w) else if -i = -1 then y (reversePoint w)
      else if -i = 0 then z (reversePoint w) else 0) = _
    rw [hy, hx, hz]
    simp only [triple]
    grind

def Witness (s : Shape) (b : Bool) (m : Nat) :=
  ∃ f, Lines (grid s) f ∧ Sym b f ∧ mass (grid s) f = m

private theorem extend {s : Shape} {b : Bool} {m : Nat} (a : Axis) (h : Witness s b m) :
    Witness (a :: s) (!b) (m * 2) := by
  obtain ⟨f, hl, hs, hm⟩ := h
  refine ⟨triple f (opposite f) zero, ?_, ?_, ?_⟩
  · exact triple_lines a hl (opposite_lines hl) (zero_lines _)
      (by intro w; unfold opposite zero; omega)
  · apply triple_sym
    · intro w
      unfold opposite
      rw [hs]
      cases b <;> simp
    · intro w
      rw [hs]
      cases b <;> simp [opposite]
    · intro w
      simp [zero]
  · change mass (axis a :: grid s) _ = _
    rw [triple_mass, opposite_mass, zero_mass, hm]
    omega

theorem cube (s : Shape) : Witness s (cubeSign s) (2^s.length) := by
  induction s with
  | nil => exact ⟨fun _ => 1, fun _ => rfl, fun _ => rfl, rfl⟩
  | cons a s ih =>
    rw [List.length_cons, Nat.pow_succ, cubeSign]
    exact extend a ih

private def const (n : Int) : Vec := fun _ => n
private theorem scalar (n : Int) : Lines [] (const n) := fun _ => rfl

theorem even_witness (a : Axis) : Witness [a] false 4 := by
  refine ⟨triple (const 1) (const 1) (const (-2)), ?_, ?_, ?_⟩
  · exact triple_lines a (scalar _) (scalar _) (scalar _) (fun _ => rfl)
  · exact triple_sym (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  · change mass [axis a] _ = _
    rw [triple_mass]
    rfl

private theorem triangle (a b : Axis) : Witness [a,b] true 6 := by
  let x := triple (const 1) (const 0) (const (-1))
  let y := triple (const 0) (const (-1)) (const 1)
  let z := triple (const (-1)) (const 1) (const 0)
  have hx : Lines [axis b] x := triple_lines b (scalar _) (scalar _) (scalar _) (fun _ => rfl)
  have hy : Lines [axis b] y := triple_lines b (scalar _) (scalar _) (scalar _) (fun _ => rfl)
  have hz : Lines [axis b] z := triple_lines b (scalar _) (scalar _) (scalar _) (fun _ => rfl)
  refine ⟨triple x y z, triple_lines a hx hy hz ?_, ?_, ?_⟩
  · intro w
    cases w with
    | nil => rfl
    | cons i w => simp only [x,y,z,triple,const]; grind
  · apply triple_sym
    · intro w
      cases w with
      | nil => rfl
      | cons i w => simp only [x,y,triple,const,reversePoint,List.map]; grind
    · intro w
      cases w with
      | nil => rfl
      | cons i w => simp only [x,y,triple,const,reversePoint,List.map]; grind
    · exact triple_sym (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  · change mass [axis a, axis b] _ = _
    unfold x y z
    rw [triple_mass, triple_mass, triple_mass, triple_mass]
    rfl

/-- The exceptional sign is achieved by a six-point configuration on
    two odd axes, multiplied by differences along all other axes. -/
theorem opposite_witness (s : Shape) (h : 2 ≤ s.length) :
    Witness s (!cubeSign s) (6 * 2^(s.length - 2)) := by
  induction s with
  | nil => simp at h
  | cons a s ih =>
    by_cases hs : 2 ≤ s.length
    · have w := extend a (ih hs)
      rw [List.length_cons, cubeSign, show s.length + 1 - 2 = (s.length - 2) + 1 by omega,
        Nat.pow_succ, ← Nat.mul_assoc]
      exact w
    · match s with
      | [] => simp at h
      | [b] => exact triangle a b
      | b :: c :: rest => simp at hs

theorem cubeSign_parity (s : Shape) : cubeSign s = true ↔ s.length % 2 = 1 := by
  induction s with
  | nil => decide
  | cons a s ih =>
    rw [cubeSign, List.length_cons]
    cases he : cubeSign s <;> simp [he] at ih ⊢ <;> omega

/-- Positive l¹ mass of the smallest block with the prescribed symmetry.
    A value of zero denotes infeasibility. -/
def minMass (s : Shape) (b : Bool) : Nat :=
  if b = cubeSign s then 2^s.length else
    match s with
    | [] => 0
    | [_] => 4
    | _ :: _ :: rest => 6 * 2^rest.length

def LeastPositive (P : Nat → Prop) (m : Nat) : Prop :=
  P m ∧ 0 < m ∧ ∀ r, P r → 0 < r → m ≤ r

theorem no_odd_scalar {m : Nat} (h : Witness [] true m) : m = 0 := by
  obtain ⟨f, _, hsym, hm⟩ := h
  have he : f [] = -f [] := hsym []
  change (f []).natAbs = m at hm
  omega

theorem sharp (s : Shape) (b : Bool) (possible : s ≠ [] ∨ b = false) :
    LeastPositive (Witness s b) (minMass s b) := by
  by_cases eq : b = cubeSign s
  · simp only [minMass.eq_def, eq, ite_true]
    refine ⟨cube s, Nat.two_pow_pos _, ?_⟩
    rintro r ⟨f, hl, _, hm⟩ hr
    have hn : f ≠ zero := by
      intro e
      rw [e, zero_mass] at hm
      omega
    have lo := (lower hl hn).1
    rw [hm, show (grid s).length = s.length by simp [grid]] at lo
    exact lo
  have flip : b = !cubeSign s := by cases b <;> cases h : cubeSign s <;> simp_all
  simp only [minMass.eq_def, eq, ite_false]
  rw [flip]
  match s with
  | [] => simp [cubeSign] at eq possible; grind
  | [a] =>
    change LeastPositive (Witness [a] false) 4
    refine ⟨even_witness a, by decide, ?_⟩
    rintro r ⟨f, hl, hs, hm⟩ hr
    have hn : f ≠ zero := by
      intro e
      rw [e, zero_mass] at hm
      omega
    rw [← hm]
    exact even_axis (a := axis a) hl hn hs
  | a :: c :: rest =>
    change LeastPositive (Witness (a :: c :: rest) (!cubeSign (a :: c :: rest)))
      (6 * 2^rest.length)
    have wp := opposite_witness (a :: c :: rest) (by simp)
    simp only [List.length_cons, Nat.succ_sub_succ_eq_sub,
      Nat.sub_zero] at wp
    refine ⟨wp, by have := Nat.two_pow_pos rest.length; omega, ?_⟩
    rintro r ⟨f, hl, hs, hm⟩ hr
    have hn : f ≠ zero := by
      intro e
      rw [e, zero_mass] at hm
      omega
    have sameSign (l : Shape) : cubeSign (grid l) = cubeSign l := by
      induction l with
      | nil => rfl
      | cons i l ih => exact congrArg Bool.not ih
    rw [← sameSign] at hs
    have lo := (lower hl hn).2 hs
    rw [hm] at lo
    simp only [grid, List.length_map, List.length_cons, Nat.pow_succ] at lo
    omega

/- Normal forms for the block meeting the faithfulness condition.
   s indexes only the odd prime axes. In the paired case the second
   block is forced by inversion, and the first block has no sign constraint.
   A binary zero-sum axis has rows u, −u. It doubles the mass, and
   exchanges even and odd symmetry exactly when its two labels are swapped. -/

def pairRows (f : Vec) := triple f (opposite f) zero

theorem pairRows_sym (b : Bool) (f : Vec) :
    Sym b (pairRows f) ↔ Sym (!b) f := by
  constructor
  · intro h w
    have t := h (1 :: w)
    change -f (reversePoint w) = if b then -f w else f w at t
    cases b <;> simp at t ⊢ <;> omega
  · intro h
    apply triple_sym
    · intro w
      unfold opposite
      rw [h]
      cases b <;> simp
    · intro w
      rw [h]
      cases b <;> simp [opposite]
    · intro w
      simp [zero]

inductive Layout where
  | odd
  | twice
  | four
  | paired (evenOrder : Bool)
  deriving DecidableEq

/-- Total absolute mass in the required block or pair of blocks.
    This is twice the dimension when all optional blocks are zero. -/
def Block (s : Shape) : Layout → Nat → Prop
  | .odd, m => Witness s true m
  | .twice, m => ∃ t, Witness s true t ∧ m = 2*t
  | .four, m => ∃ t, Witness s false t ∧ m = 2*t
  | .paired even, m => ∃ f, Lines (grid s) f ∧
      m = 2 * (if even then 2 else 1) * mass (grid s) f

def predictedMass (s : Shape) : Layout → Nat
  | .odd => minMass s true
  | .twice => 2 * minMass s true
  | .four => 2 * minMass s false
  | .paired even => 2 * (if even then 2 else 1) * 2^s.length

private theorem double_least {P : Nat → Prop} {m : Nat} (h : LeastPositive P m) :
    LeastPositive (fun n => ∃ t, P t ∧ n = 2*t) (2*m) := by
  obtain ⟨hp, hpos, hlo⟩ := h
  refine ⟨⟨m, hp, rfl⟩, by omega, ?_⟩
  rintro n ⟨t, ht, rfl⟩ hn
  have := hlo t ht (by omega)
  omega

theorem order_two_impossible {m : Nat} (h : Block [] .twice m) : m = 0 := by
  obtain ⟨t, ht, he⟩ := h
  have := no_odd_scalar ht
  omega

theorem block_minimum (s : Shape) (kind : Layout)
    (valid : s ≠ [] ∨ kind = .four ∨ (∃ e, kind = .paired e)) :
    LeastPositive (Block s kind) (predictedMass s kind) := by
  cases kind with
  | odd => exact sharp s true (by simp_all)
  | twice => exact double_least (sharp s true (by simp_all))
  | four => exact double_least (sharp s false (by simp))
  | paired even =>
    obtain ⟨f, hl, _, hm⟩ := cube s
    refine ⟨⟨f, hl, by rw [hm]; rfl⟩, ?_, ?_⟩
    · have hp := Nat.two_pow_pos s.length
      cases even <;> simp only [predictedMass, Bool.false_eq_true, ite_false, ite_true] <;> omega
    · rintro r ⟨g, hg, he⟩ hr
      have hn : g ≠ zero := by
        intro e
        rw [e, zero_mass, Nat.mul_zero] at he
        omega
      have lo := (lower hg hn).1
      rw [show (grid s).length = s.length by simp [grid]] at lo
      rw [he]
      exact Nat.mul_le_mul_left _ lo

/-- Optional blocks contribute nonnegative mass. -/
theorem dimension_bound {s : Shape} {kind : Layout} {m n : Nat}
    (valid : s ≠ [] ∨ kind = .four ∨ (∃ e, kind = .paired e))
    (h : Block s kind m) (hm : 0 < m) (fits : m ≤ 2*n) :
    predictedMass s kind ≤ 2*n :=
  Nat.le_trans ((block_minimum s kind valid).2.2 m h hm) fits

/-- The order is described by its odd prime count r and its layout.
    This returns the complex dimension, not the absolute mass. -/
def formula (r : Nat) : Layout → Nat
  | .paired e => if e then 2^(r+1) else 2^r
  | .odd =>
    if r = 0 then 0 else if r % 2 = 1 then 2^(r-1) else 3 * 2^(r-2)
  | .twice =>
    if r = 0 then 0 else if r % 2 = 1 then 2^r else 3 * 2^(r-1)
  | .four =>
    if r = 1 then 4 else if r % 2 = 0 then 2^r else 3 * 2^(r-1)

theorem mass_formula (s : Shape) (kind : Layout) :
    predictedMass s kind = 2 * formula s.length kind := by
  cases kind with
  | paired e =>
    cases e <;> simp [predictedMass, formula, Nat.pow_succ] <;> omega
  | odd | twice | four =>
    match s with
    | [] => rfl
    | [_] => rfl
    | a :: b :: rest =>
      have h := cubeSign_parity (a :: b :: rest)
      simp only [List.length_cons] at h
      cases he : cubeSign (a :: b :: rest) <;>
        simp only [predictedMass, minMass.eq_def, formula, he, List.length_cons,
          Nat.succ_sub_succ_eq_sub, Nat.sub_zero, Nat.pow_succ] <;>
        rw [he] at h <;> grind

theorem minimum_dimension (s : Shape) (kind : Layout)
    (valid : s ≠ [] ∨ kind = .four ∨ (∃ e, kind = .paired e)) :
    LeastPositive (fun d => Block s kind (2*d)) (formula s.length kind) := by
  have h := block_minimum s kind valid
  rw [mass_formula] at h
  obtain ⟨fit, pos, low⟩ := h
  refine ⟨fit, by omega, ?_⟩
  intro d hd hpos
  have := low (2*d) hd (by omega)
  omega

/-- Small reference cases in the normal form. Each [] within the shape
    denotes an axis of width three. Extra labels have no effect on the bound. -/
example : predictedMass [[]] .four = 2*4 := by decide
example : predictedMass [[],[2,-2]] .twice = 2*6 := by decide
example : predictedMass [[],[2,-2]] .four = 2*4 := by decide
example : predictedMass [[],[2,-2]] (.paired false) = 2*4 := by decide
example : predictedMass [[],[2,-2]] (.paired true) = 2*8 := by decide

end GaloisSplit.Dimension
