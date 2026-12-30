import Std
import Counting

/-! From exponents to the labels of `Counting.lean` (Lemma 1 of EXACT.md).

A block `(q, s)` stands for an exact prime power `qᵉ ∣ N`, with `s = qᵉ⁻¹`; its
modulus is `q * s`. The residue of `x` modulo `q * s` is split as
`s * digit + resid` with `resid < s`. The moduli of the blocks are assumed pairwise
coprime; primality is not needed. `N` is the product of the moduli, and for the
block at position `i` the modulus `pm L i` is `N / q`, the product of `s` and the
other moduli (`prod_eq`).

Main results, for distinct exponents below `N`:
* `encode_injective`: digits and residual parts determine the exponent;
* `pair_iff_adj`: `x ≡ y (mod N/q)` iff the labels differ in digit `q` only;
* `two_iff`: colour `q` has two different pairs in the same sense on both sides;
* `counting_for_exponents`: Lemma 1, `D ≤ 2(v - k - 1)`, stated for exponents.

To check, from this directory (the compiled `Counting` goes to a scratch directory):

    mkdir -p /tmp/garois90 && lean -o /tmp/garois90/Counting.olean Counting.lean
    LEAN_PATH=/tmp/garois90 lean Labels.lean -/
namespace GaloisSplit.Labels
open GaloisSplit.Counting

/-- `(q, s)`: modulus `q * s`, digit `x % (q*s) / s`, residual part `x % (q*s) % s`. -/
abbrev Block := Nat × Nat

def md (b : Block) : Nat := b.1 * b.2
def digit (b : Block) (x : Nat) : Nat := x % md b / b.2
def resid (b : Block) (x : Nat) : Nat := x % md b % b.2

/-- The digits of `x`, one per block, in front of a given residual part `r`. -/
def digs {β : Type} (r : β) : (L : List Block) → Nat → Lab β L.length
  | [], _ => r
  | b :: L, x => (digit b x, digs r L x)

/-- The label of an exponent: its digits, and all residual parts as `β`. -/
def encode (L : List Block) (x : Nat) : Lab (List Nat) L.length :=
  digs (L.map (fun b => resid b x)) L x

/-- `N`, the product of the moduli. -/
def prodM : List Block → Nat
  | [] => 1
  | b :: L => md b * prodM L

/-- The prime `q` of block `i`. -/
def qAt : List Block → Nat → Nat
  | [], _ => 1
  | b :: _, 0 => b.1
  | _ :: L, i+1 => qAt L i

/-- `N / q` for block `i`: `s` times the other moduli. -/
def pm : List Block → Nat → Nat
  | [], _ => 1
  | b :: L, 0 => b.2 * prodM L
  | b :: L, i+1 => md b * pm L i

/-- Pairwise coprime moduli. -/
def Coprimes (L : List Block) : Prop := L.Pairwise (fun a b => Nat.Coprime (md a) (md b))

/-- Congruence. -/
def E (m x y : Nat) : Prop := x % m = y % m

theorem prod_eq (L : List Block) (i : Nat) (hi : i < L.length) :
    prodM L = qAt L i * pm L i := by
  induction L generalizing i with
  | nil => simp at hi
  | cons b L ih =>
    cases i with
    | zero => simp [prodM, qAt, pm, md, Nat.mul_assoc]
    | succ i =>
      simp only [prodM, qAt, pm]
      rw [ih i (by simp at hi; omega), Nat.mul_left_comm]

theorem pm_dvd (L : List Block) (i : Nat) : pm L i ∣ prodM L := by
  induction L generalizing i with
  | nil => simp [pm, prodM]
  | cons b L ih =>
    cases i with
    | zero => exact Nat.mul_dvd_mul_right (Nat.dvd_mul_left _ _) _
    | succ i => exact Nat.mul_dvd_mul_left _ (ih i)

/-! ## Congruences -/

theorem E_of_dvd {m n x y : Nat} (h : m ∣ n) (e : E n x y) : E m x y := by
  unfold E at *
  rw [← Nat.mod_mod_of_dvd x h, ← Nat.mod_mod_of_dvd y h, e]

theorem E_symm {m x y : Nat} (e : E m x y) : E m y x := e.symm

/-- The Chinese remainder theorem for two coprime moduli. -/
theorem E_mul {a b x y : Nat} (h : Nat.Coprime a b) :
    E (a * b) x y ↔ E a x y ∧ E b x y := by
  refine ⟨fun e => ⟨E_of_dvd (Nat.dvd_mul_right a b) e, E_of_dvd (Nat.dvd_mul_left b a) e⟩, ?_⟩
  have key : ∀ x y, x ≤ y → E a x y → E b x y → E (a * b) x y := by
    intro x y hxy ea eb
    have da := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq ea.symm)
    have db := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq eb.symm)
    obtain ⟨c, hc⟩ := h.mul_dvd_of_dvd_of_dvd da db
    have : y = x + a * b * c := by omega
    show x % (a * b) = y % (a * b)
    rw [this, Nat.add_mul_mod_self_left]
  rintro ⟨ea, eb⟩
  by_cases hxy : x ≤ y
  · exact key x y hxy ea eb
  · exact E_symm (key y x (by omega) (E_symm ea) (E_symm eb))

theorem coprime_prod {b : Block} {L : List Block} (h : ∀ c, c ∈ L → Nat.Coprime (md b) (md c)) :
    Nat.Coprime (md b) (prodM L) := by
  induction L with
  | nil => exact Nat.coprime_one_right _
  | cons c L ih =>
    exact Nat.Coprime.mul_right (h c (by simp)) (ih (fun d hd => h d (by simp [hd])))

theorem E_prod (L : List Block) (hc : Coprimes L) (x y : Nat) :
    E (prodM L) x y ↔ ∀ b, b ∈ L → E (md b) x y := by
  induction L with
  | nil => simp [E, prodM, Nat.mod_one]
  | cons b L ih =>
    have h := List.pairwise_cons.1 hc
    simp only [prodM, E_mul (coprime_prod h.1), ih h.2, List.mem_cons, forall_eq_or_imp]

theorem resid_eq (b : Block) (x : Nat) : resid b x = x % b.2 :=
  Nat.mod_mod_of_dvd x (Nat.dvd_mul_left b.2 b.1)

/-- A residue modulo `q * s` is its digit and its residual part. -/
theorem E_md (b : Block) (x y : Nat) :
    E (md b) x y ↔ E b.2 x y ∧ digit b x = digit b y := by
  constructor
  · intro e
    exact ⟨E_of_dvd (Nat.dvd_mul_left b.2 b.1) e, by simp [digit, show x % md b = y % md b from e]⟩
  · rintro ⟨e, d⟩
    have hx := Nat.div_add_mod (x % md b) b.2
    have hy := Nat.div_add_mod (y % md b) b.2
    have rx : x % md b % b.2 = y % md b % b.2 := by
      rw [← resid, ← resid, resid_eq, resid_eq]; exact e
    unfold E; unfold digit at d; rw [← hx, ← hy, d, rx]

/-! ## Labels -/

theorem digs_eq {β : Type} (r r' : β) (L : List Block) (x y : Nat) :
    digs r L x = digs r' L y ↔ r = r' ∧ ∀ b, b ∈ L → digit b x = digit b y := by
  induction L with
  | nil => show r = r' ↔ _; simp
  | cons b L ih =>
    show (digit b x, digs r L x) = (digit b y, digs r' L y) ↔ _
    rw [Prod.mk.injEq, ih]
    simp only [List.mem_cons, forall_eq_or_imp]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h1, h3⟩
    · rintro ⟨h2, h1, h3⟩; exact ⟨h1, h2, h3⟩

/-- Digits equal outside block `i`, different at `i`. -/
def Off : List Block → Nat → Nat → Nat → Prop
  | [], _, _, _ => False
  | b :: L, 0, x, y => digit b x ≠ digit b y ∧ ∀ c, c ∈ L → digit c x = digit c y
  | b :: L, i+1, x, y => digit b x = digit b y ∧ Off L i x y

theorem adj_digs {β : Type} (r r' : β) (L : List Block) (i x y : Nat) :
    Adj L.length i (digs r L x) (digs r' L y) ↔ r = r' ∧ Off L i x y := by
  induction L generalizing i with
  | nil => simp [Adj, Off]
  | cons b L ih =>
    cases i with
    | zero =>
      simp only [List.length_cons, Adj, digs, Off, digs_eq]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h1, h3⟩
      · rintro ⟨h2, h1, h3⟩; exact ⟨h1, h2, h3⟩
    | succ i =>
      simp only [List.length_cons, Adj, digs, Off, ih]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h1, h3⟩
      · rintro ⟨h2, h1, h3⟩; exact ⟨h1, h2, h3⟩

theorem resids_eq (L : List Block) (x y : Nat) :
    L.map (fun b => resid b x) = L.map (fun b => resid b y) ↔ ∀ b, b ∈ L → E b.2 x y := by
  rw [List.map_inj_left]; simp only [resid_eq, E]

theorem adj_encode (L : List Block) (i x y : Nat) :
    Adj L.length i (encode L x) (encode L y) ↔ (∀ b, b ∈ L → E b.2 x y) ∧ Off L i x y := by
  rw [encode, encode, adj_digs, resids_eq]

theorem off_lt {L : List Block} {i x y : Nat} (h : Off L i x y) : i < L.length := by
  induction L generalizing i with
  | nil => exact h.elim
  | cons b L ih =>
    cases i with
    | zero => simp
    | succ i => simpa using ih h.2

/-! ## The two directions of `pair_iff_adj` -/

theorem cong_of_off (L : List Block) (hc : Coprimes L) (i x y : Nat)
    (hr : ∀ b, b ∈ L → E b.2 x y) (ho : Off L i x y) : E (pm L i) x y := by
  induction L generalizing i with
  | nil => exact ho.elim
  | cons b L ih =>
    have h := List.pairwise_cons.1 hc
    have hr' : ∀ c, c ∈ L → E c.2 x y := fun c hc => hr c (by simp [hc])
    cases i with
    | zero =>
      have cop := Nat.Coprime.coprime_dvd_left (Nat.dvd_mul_left b.2 b.1) (coprime_prod h.1)
      simp only [pm]
      refine (E_mul cop).2 ⟨hr b (by simp), (E_prod L h.2 x y).2 fun c hc' => ?_⟩
      exact (E_md c x y).2 ⟨hr' c hc', ho.2 c hc'⟩
    | succ i =>
      have cop := Nat.Coprime.coprime_dvd_right (pm_dvd L i) (coprime_prod h.1)
      simp only [pm]
      exact (E_mul cop).2 ⟨(E_md b x y).2 ⟨hr b (by simp), ho.1⟩, ih h.2 i hr' ho.2⟩

theorem off_of_cong (L : List Block) (hc : Coprimes L) (i x y : Nat) (hi : i < L.length)
    (e : E (pm L i) x y) :
    (∀ b, b ∈ L → E b.2 x y) ∧ (Off L i x y ∨ ∀ b, b ∈ L → E (md b) x y) := by
  induction L generalizing i with
  | nil => simp at hi
  | cons b L ih =>
    have h := List.pairwise_cons.1 hc
    cases i with
    | zero =>
      have cop := Nat.Coprime.coprime_dvd_left (Nat.dvd_mul_left b.2 b.1) (coprime_prod h.1)
      simp only [pm] at e
      obtain ⟨eb, eL⟩ := (E_mul cop).1 e
      have eL' := (E_prod L h.2 x y).1 eL
      refine ⟨?_, ?_⟩
      · simp only [List.mem_cons, forall_eq_or_imp]
        exact ⟨eb, fun c hc' => ((E_md c x y).1 (eL' c hc')).1⟩
      · by_cases d : digit b x = digit b y
        · right; simp only [List.mem_cons, forall_eq_or_imp]
          exact ⟨(E_md b x y).2 ⟨eb, d⟩, eL'⟩
        · left; exact ⟨d, fun c hc' => ((E_md c x y).1 (eL' c hc')).2⟩
    | succ i =>
      have cop := Nat.Coprime.coprime_dvd_right (pm_dvd L i) (coprime_prod h.1)
      simp only [pm] at e
      obtain ⟨eb, eL⟩ := (E_mul cop).1 e
      obtain ⟨r, o⟩ := ih h.2 i (by simp at hi; omega) eL
      obtain ⟨eb2, db⟩ := (E_md b x y).1 eb
      refine ⟨?_, ?_⟩
      · simp only [List.mem_cons, forall_eq_or_imp]; exact ⟨eb2, r⟩
      · rcases o with o | o
        · left; exact ⟨db, o⟩
        · right; simp only [List.mem_cons, forall_eq_or_imp]; exact ⟨eb, o⟩

theorem eq_of_E {N x y : Nat} (hx : x < N) (hy : y < N) (e : E N x y) : x = y := by
  unfold E at e; rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at e

/-! ## Main statements -/

theorem encode_injective (L : List Block) (hc : Coprimes L) {x y : Nat}
    (hx : x < prodM L) (hy : y < prodM L) (h : encode L x = encode L y) : x = y := by
  obtain ⟨r, d⟩ := (digs_eq _ _ L x y).1 h
  have r' := (resids_eq L x y).1 r
  exact eq_of_E hx hy ((E_prod L hc x y).2 fun b hb => (E_md b x y).2 ⟨r' b hb, d b hb⟩)

/-- A `q`-pair of the paper is exactly an adjacency in digit `q`. -/
theorem pair_iff_adj (L : List Block) (hc : Coprimes L) {i x y : Nat} (hi : i < L.length)
    (hx : x < prodM L) (hy : y < prodM L) (hne : x ≠ y) :
    E (pm L i) x y ↔ Adj L.length i (encode L x) (encode L y) := by
  rw [adj_encode]
  constructor
  · intro e
    obtain ⟨r, o⟩ := off_of_cong L hc i x y hi e
    refine ⟨r, o.resolve_right fun all => hne (eq_of_E hx hy ((E_prod L hc x y).2 all))⟩
  · rintro ⟨r, o⟩
    exact cong_of_off L hc i x y r o

/-- Colour `i` has a pair among the exponents `S`. -/
def OneE (L : List Block) (i : Nat) (S : List Nat) : Prop :=
  ∃ x y, x ∈ S ∧ y ∈ S ∧ x ≠ y ∧ E (pm L i) x y

/-- Colour `i` has two different unordered pairs among the exponents `S`. -/
def TwoE (L : List Block) (i : Nat) (S : List Nat) : Prop :=
  ∃ x y z w, x ∈ S ∧ y ∈ S ∧ z ∈ S ∧ w ∈ S ∧ x ≠ y ∧ z ≠ w ∧
    E (pm L i) x y ∧ E (pm L i) z w ∧ ¬(x = z ∧ y = w) ∧ ¬(x = w ∧ y = z)

theorem adj_ne {L : List Block} {i x y : Nat} (h : Adj L.length i (encode L x) (encode L y)) :
    x ≠ y := by
  rintro rfl
  exact ((adj_encode L i x x).1 h).2 |> fun o => by
    induction L generalizing i with
    | nil => exact o.elim
    | cons b L ih =>
      cases i with
      | zero => exact o.1 rfl
      | succ i => exact ih (by simpa [adj_encode] using
          (⟨fun c _ => rfl, o.2⟩ : (∀ c, c ∈ L → E c.2 x x) ∧ Off L i x x)) o.2

theorem one_iff (L : List Block) (hc : Coprimes L) {i : Nat} (hi : i < L.length) (S : List Nat)
    (hS : ∀ x, x ∈ S → x < prodM L) : OneE L i S ↔ One L.length i (S.map (encode L)) := by
  constructor
  · rintro ⟨x, y, hx, hy, hne, e⟩
    exact ⟨_, _, List.mem_map_of_mem hx, List.mem_map_of_mem hy,
      (pair_iff_adj L hc hi (hS x hx) (hS y hy) hne).1 e⟩
  · rintro ⟨_, _, hx, hy, a⟩
    obtain ⟨x, hx', rfl⟩ := List.mem_map.1 hx
    obtain ⟨y, hy', rfl⟩ := List.mem_map.1 hy
    have hne := adj_ne a
    exact ⟨x, y, hx', hy', hne, (pair_iff_adj L hc hi (hS x hx') (hS y hy') hne).2 a⟩

theorem two_iff (L : List Block) (hc : Coprimes L) {i : Nat} (hi : i < L.length) (S : List Nat)
    (hS : ∀ x, x ∈ S → x < prodM L) : TwoE L i S ↔ Two L.length i (S.map (encode L)) := by
  have inj := fun {x y} (hx : x ∈ S) (hy : y ∈ S) => encode_injective L hc (hS x hx) (hS y hy)
  constructor
  · rintro ⟨x, y, z, w, hx, hy, hz, hw, n1, n2, e1, e2, c1, c2⟩
    refine ⟨_, _, _, _, List.mem_map_of_mem hx, List.mem_map_of_mem hy, List.mem_map_of_mem hz,
      List.mem_map_of_mem hw, (pair_iff_adj L hc hi (hS x hx) (hS y hy) n1).1 e1,
      (pair_iff_adj L hc hi (hS z hz) (hS w hw) n2).1 e2, ?_, ?_⟩
    · exact fun ⟨a, b⟩ => c1 ⟨inj hx hz a, inj hy hw b⟩
    · exact fun ⟨a, b⟩ => c2 ⟨inj hx hw a, inj hy hz b⟩
  · rintro ⟨_, _, _, _, hx, hy, hz, hw, a1, a2, c1, c2⟩
    obtain ⟨x, hx', rfl⟩ := List.mem_map.1 hx
    obtain ⟨y, hy', rfl⟩ := List.mem_map.1 hy
    obtain ⟨z, hz', rfl⟩ := List.mem_map.1 hz
    obtain ⟨w, hw', rfl⟩ := List.mem_map.1 hw
    have n1 := adj_ne a1
    have n2 := adj_ne a2
    exact ⟨x, y, z, w, hx', hy', hz', hw', n1, n2,
      (pair_iff_adj L hc hi (hS x hx') (hS y hy') n1).2 a1,
      (pair_iff_adj L hc hi (hS z hz') (hS w hw') n2).2 a2,
      fun ⟨a, b⟩ => c1 ⟨congrArg _ a, congrArg _ b⟩,
      fun ⟨a, b⟩ => c2 ⟨congrArg _ a, congrArg _ b⟩⟩

theorem nodup_map {α γ : Type} (f : α → γ) (S : List α) (hS : S.Nodup)
    (inj : ∀ x y, x ∈ S → y ∈ S → f x = f y → x = y) : (S.map f).Nodup := by
  induction S with
  | nil => simp
  | cons a S ih =>
    have h := List.nodup_cons.1 hS
    refine List.nodup_cons.2 ⟨fun hm => ?_, ih h.2 fun x y hx hy => inj x y (by simp [hx]) (by simp [hy])⟩
    obtain ⟨b, hb, e⟩ := List.mem_map.1 hm
    exact h.1 (inj b a (by simp [hb]) (by simp) e ▸ hb)

/-- Lemma 1 for exponents: if every prime of `N` has a pair among the distinct exponents
`S`, the number `D` of primes with two pairs satisfies `D ≤ 2(|S| - k - 1)`. -/
theorem counting_for_exponents (L : List Block) (hc : Coprimes L) (S : List Nat)
    (hS0 : S ≠ []) (hn : S.Nodup) (hS : ∀ x, x ∈ S → x < prodM L)
    (all : ∀ i, i < L.length → OneE L i S) :
    cnt (fun i => TwoE L i S) L.length + 2 * (L.length + 1) ≤ 2 * S.length := by
  have hV : (S.map (encode L)).Nodup := nodup_map _ S hn fun x y hx hy =>
    encode_injective L hc (hS x hx) (hS y hy)
  have h := counting L.length (S.map (encode L)) (by simpa using hS0) hV
    (fun i hi => (one_iff L hc hi S hS).1 (all i hi))
  have m := cnt_mono (p := fun i => TwoE L i S) (q := fun i => Two L.length i (S.map (encode L)))
    L.length (fun i hi t => (two_iff L hc hi S hS).1 t)
  simp only [List.length_map] at h
  omega

/-! ## N = 60 = 4 · 3 · 5: the residual part is needed -/

def L60 : List Block := [(2, 2), (3, 1), (5, 1)]

example : prodM L60 = 60 ∧ pm L60 0 = 30 := ⟨rfl, rfl⟩
example : encode L60 30 = ((1, (0, (0, [0, 0, 0]))) : Lab (List Nat) 3) := rfl
example : encode L60 15 = ((1, (0, (0, [1, 0, 0]))) : Lab (List Nat) 3) := rfl

theorem coprimes60 : Coprimes L60 := by
  simp [Coprimes, L60, md, Nat.Coprime]

/-- 0 and 30 form a 2-pair, and so are adjacent in digit 2; 0 and 15 are not. -/
example : Adj 3 0 (encode L60 0) (encode L60 30) ∧ ¬ Adj 3 0 (encode L60 0) (encode L60 15) := by
  refine ⟨(pair_iff_adj L60 coprimes60 (by decide) (by decide) (by decide) (by decide)).1 rfl,
    fun h => ?_⟩
  have := (pair_iff_adj L60 coprimes60 (i := 0) (by decide) (by decide) (by decide)
    (by decide)).2 h
  simp [E, pm, prodM, L60, md] at this

#print axioms encode_injective
#print axioms pair_iff_adj
#print axioms two_iff
#print axioms counting_for_exponents
end GaloisSplit.Labels
