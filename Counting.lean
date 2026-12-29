import Std

/-! Lemma 1 of EXACT.md. A label is k digits in front of a residual part β
(the residues that survive every contraction). Colour i joins two labels that
differ only in digit i. If each colour joins some pair of a finite label set V,
the number of colours joining at least two pairs is at most 2(|V| - k - 1).

The proof removes the first digit, so no graph theory is needed. -/
namespace GaloisSplit.Counting
open Classical

variable {β : Type}

def Lab (β : Type) : Nat → Type
  | 0 => β
  | k+1 => Nat × Lab β k

/-- Equal outside digit i, different in digit i. -/
def Adj : (k : Nat) → Nat → Lab β k → Lab β k → Prop
  | 0, _, _, _ => False
  | _+1, 0, x, y => x.1 ≠ y.1 ∧ x.2 = y.2
  | k+1, i+1, x, y => x.1 = y.1 ∧ Adj k i x.2 y.2

/-- Colour i joins a pair in V. -/
def One (k i : Nat) (V : List (Lab β k)) : Prop :=
  ∃ x y, x ∈ V ∧ y ∈ V ∧ Adj k i x y

/-- Colour i joins two different unordered pairs in V. -/
def Two (k i : Nat) (V : List (Lab β k)) : Prop :=
  ∃ x y z w, x ∈ V ∧ y ∈ V ∧ z ∈ V ∧ w ∈ V ∧ Adj k i x y ∧ Adj k i z w ∧
    ¬(x = z ∧ y = w) ∧ ¬(x = w ∧ y = z)

/-- Number of i < k with p i. -/
noncomputable def cnt (p : Nat → Prop) : Nat → Nat
  | 0 => 0
  | k+1 => (if p 0 then 1 else 0) + cnt (fun i => p (i+1)) k

theorem cnt_or {p q r : Nat → Prop} (k : Nat) (h : ∀ i, i < k → p i → q i ∨ r i) :
    cnt p k ≤ cnt q k + cnt r k := by
  induction k generalizing p q r with
  | zero => simp [cnt]
  | succ k ih =>
    have t := ih (p := fun i => p (i+1)) (q := fun i => q (i+1)) (r := fun i => r (i+1))
      (fun i hi => h (i+1) (by omega))
    have a := h 0 (by omega)
    simp only [cnt]
    have b : (if p 0 then 1 else 0) ≤ (if q 0 then 1 else 0) + (if r 0 then 1 else 0) := by
      by_cases hp : p 0
      · rcases a hp with h | h <;> simp [hp, h]
      · simp [hp]
    omega

theorem cnt_mono {p q : Nat → Prop} (k : Nat) (h : ∀ i, i < k → p i → q i) :
    cnt p k ≤ cnt q k := by
  induction k generalizing p q with
  | zero => simp [cnt]
  | succ k ih =>
    have t := ih (p := fun i => p (i+1)) (q := fun i => q (i+1)) (fun i hi => h (i+1) (by omega))
    have a := h 0 (by omega)
    simp only [cnt]
    have b : (if p 0 then 1 else 0) ≤ (if q 0 then 1 else 0) := by
      by_cases hp : p 0
      · simp [hp, a hp]
      · simp [hp]
    omega

theorem exists_dedup {α : Type} (l : List α) : ∃ d : List α, d.Nodup ∧ ∀ a, a ∈ d ↔ a ∈ l := by
  induction l with
  | nil => exact ⟨[], by simp, by simp⟩
  | cons b l ih =>
    obtain ⟨d, hd, hm⟩ := ih
    by_cases hb : b ∈ l
    · refine ⟨d, hd, fun a => ?_⟩
      rw [hm, List.mem_cons]
      exact ⟨Or.inr, fun h => h.elim (fun e => e ▸ hb) id⟩
    · refine ⟨b :: d, List.nodup_cons.2 ⟨fun h => hb ((hm b).1 h), hd⟩, fun a => ?_⟩
      simp [hm]

/-- Distinct quotient labels, with a representative g of each class. -/
structure Quot (k : Nat) (V : List (Lab β (k+1))) (Q : List (Lab β k))
    (g : Lab β k → Lab β (k+1)) : Prop where
  nodup : Q.Nodup
  mem : ∀ b, b ∈ Q ↔ ∃ x, x ∈ V ∧ x.2 = b
  sec : ∀ b, b ∈ Q → g b ∈ V ∧ (g b).2 = b

theorem exists_quot (k : Nat) (V : List (Lab β (k+1))) (hV : V ≠ []) :
    ∃ Q g, Quot k V Q g := by
  obtain ⟨d, hd, hm⟩ := exists_dedup (V.map (fun x => x.2))
  have hm' : ∀ b, b ∈ d ↔ ∃ x, x ∈ V ∧ x.2 = b := fun b => by rw [hm, List.mem_map]
  obtain ⟨v, _⟩ := List.exists_mem_of_ne_nil V hV
  have : ∀ b, ∃ x : Lab β (k+1), b ∈ d → x ∈ V ∧ x.2 = b := fun b => by
    by_cases hb : b ∈ d
    · obtain ⟨x, hx⟩ := (hm' b).1 hb
      exact ⟨x, fun _ => hx⟩
    · exact ⟨v, fun h => absurd h hb⟩
  obtain ⟨g, hg⟩ := Classical.axiomOfChoice this
  exact ⟨d, g, hd, hm', hg⟩

/-- Elements that are not representatives count towards the loss of labels. -/
theorem length_add {k : Nat} {V : List (Lab β (k+1))} {Q : List (Lab β k)}
    {g : Lab β k → Lab β (k+1)} (hq : Quot k V Q g) (E : List (Lab β (k+1)))
    (hE : E.Nodup) (hs : ∀ e, e ∈ E → e ∈ V ∧ g e.2 ≠ e) :
    Q.length + E.length ≤ V.length := by
  have hn : (Q.map g ++ E).Nodup := by
    refine List.nodup_append.2 ⟨?_, hE, ?_⟩
    · refine List.pairwise_map.2 (hq.nodup.imp_of_mem ?_)
      intro a b ha hb hab h
      exact hab ((hq.sec a ha).2.symm.trans ((congrArg (fun x => x.2) h).trans (hq.sec b hb).2))
    · intro a ha b hb hab
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ha
      subst hab
      exact (hs _ hb).2 (congrArg g (hq.sec c hc).2)
  have hsub : Q.map g ++ E ⊆ V := by
    intro a ha
    rcases List.mem_append.1 ha with h | h
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 h
      exact (hq.sec c hc).1
    · exact (hs a h).1
  simpa using hn.length_le_of_subset hsub

theorem head_loss {k : Nat} {V : List (Lab β (k+1))} {Q : List (Lab β k)}
    {g : Lab β k → Lab β (k+1)} (hq : Quot k V Q g) (h : One (k+1) 0 V) :
    Q.length + 1 ≤ V.length := by
  obtain ⟨x, y, hx, hy, hne, he⟩ := h
  by_cases hg : g x.2 = x
  · refine length_add hq [y] (by simp) ?_
    intro e h'
    obtain rfl := List.mem_singleton.1 h'
    exact ⟨hy, fun h2 => hne (congrArg (fun t => t.1) (hg.symm.trans ((congrArg g he).trans h2)))⟩
  · refine length_add hq [x] (by simp) ?_
    intro e h'
    obtain rfl := List.mem_singleton.1 h'
    exact ⟨hx, hg⟩

theorem one_tail {k i : Nat} {V : List (Lab β (k+1))} {Q : List (Lab β k)}
    {g : Lab β k → Lab β (k+1)} (hq : Quot k V Q g) (h : One (k+1) (i+1) V) : One k i Q := by
  obtain ⟨x, y, hx, hy, _, ha⟩ := h
  exact ⟨x.2, y.2, (hq.mem _).2 ⟨x, hx, rfl⟩, (hq.mem _).2 ⟨y, hy, rfl⟩, ha⟩

theorem quot_ne_nil {k : Nat} {V : List (Lab β (k+1))} {Q : List (Lab β k)}
    {g : Lab β k → Lab β (k+1)} (hq : Quot k V Q g) (hV : V ≠ []) : Q ≠ [] := by
  obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil V hV
  exact List.ne_nil_of_mem ((hq.mem _).2 ⟨v, hv, rfl⟩)

/-- One pair per colour forms a forest: at most |V| - 1 colours occur. -/
theorem forest (k : Nat) (V : List (Lab β k)) (hV : V ≠ []) :
    V.Nodup → cnt (fun i => One k i V) k + 1 ≤ V.length := by
  induction k with
  | zero =>
    intro _
    have := List.length_pos_iff.2 hV
    simp only [cnt]; omega
  | succ k ih =>
    intro _
    obtain ⟨Q, g, hq⟩ := exists_quot k V hV
    have a := ih Q (quot_ne_nil hq hV) hq.nodup
    have b := cnt_mono k (fun i _ (h : One (k+1) (i+1) V) => one_tail hq h)
    have c := length_add hq [] (by simp) (by simp)
    simp only [cnt]
    by_cases h : One (k+1) 0 V
    · have := head_loss hq h
      simp only [h, ite_true]; omega
    · simp only [List.length_nil] at c
      simp only [h, ite_false]; omega

/-- A class of the quotient containing at least two labels. -/
def Fat {k : Nat} (V : List (Lab β (k+1))) (b : Lab β k) : Prop :=
  ∃ x y, x ∈ V ∧ y ∈ V ∧ x ≠ y ∧ x.2 = b ∧ y.2 = b

theorem fat_loss {k : Nat} {V : List (Lab β (k+1))} {Q : List (Lab β k)}
    {g : Lab β k → Lab β (k+1)} (hq : Quot k V Q g) :
    Q.length + (Q.filter (fun b => decide (Fat V b))).length ≤ V.length := by
  have : ∀ b, ∃ e : Lab β (k+1), Fat V b → e ∈ V ∧ e.2 = b ∧ g b ≠ e := fun b => by
    by_cases hb : Fat V b
    · obtain ⟨x, y, hx, hy, hne, h1, h2⟩ := hb
      by_cases hg : g b = x
      · exact ⟨y, fun _ => ⟨hy, h2, fun h => hne (hg.symm.trans h)⟩⟩
      · exact ⟨x, fun _ => ⟨hx, h1, hg⟩⟩
    · exact ⟨g b, fun h => absurd h hb⟩
  obtain ⟨e, he⟩ := Classical.axiomOfChoice this
  have hf : ∀ b, b ∈ Q.filter (fun b => decide (Fat V b)) → Fat V b := fun b hb => by
    simpa using (List.mem_filter.1 hb).2
  have := length_add hq ((Q.filter (fun b => decide (Fat V b))).map e) ?_ ?_
  · simpa using this
  · refine List.pairwise_map.2 ((hq.nodup.filter _).imp_of_mem ?_)
    intro a b ha hb hab h
    exact hab ((he a (hf a ha)).2.1.symm.trans
      ((congrArg (fun x => x.2) h).trans (he b (hf b hb)).2.1))
  · intro x hx
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
    obtain ⟨h1, h2, h3⟩ := he b (hf b hb)
    exact ⟨h1, by rw [h2]; exact h3⟩

/-- If the first colour joins two pairs, at least two labels are lost. -/
theorem head_loss_two {k : Nat} {V : List (Lab β (k+1))} {Q : List (Lab β k)}
    {g : Lab β k → Lab β (k+1)} (hq : Quot k V Q g) (h : Two (k+1) 0 V) :
    Q.length + 2 ≤ V.length := by
  obtain ⟨x, y, z, w, hx, hy, hz, hw, ⟨n1, e1⟩, ⟨n2, e2⟩, h1, h2⟩ := h
  -- two non-representatives, one from each pair, or two from one class
  have key : ∃ p q, p ∈ V ∧ q ∈ V ∧ p ≠ q ∧ g p.2 ≠ p ∧ g q.2 ≠ q := by
    have nx : g x.2 ≠ x ∨ g y.2 ≠ y := by
      by_cases hg : g x.2 = x
      · exact Or.inr fun h => n1 (congrArg (fun t => t.1) (hg.symm.trans ((congrArg g e1).trans h)))
      · exact Or.inl hg
    have nz : g z.2 ≠ z ∨ g w.2 ≠ w := by
      by_cases hg : g z.2 = z
      · exact Or.inr fun h => n2 (congrArg (fun t => t.1) (hg.symm.trans ((congrArg g e2).trans h)))
      · exact Or.inl hg
    have hxy : x ≠ y := fun h => n1 (congrArg (fun t => t.1) h)
    have hzw : z ≠ w := fun h => n2 (congrArg (fun t => t.1) h)
    -- if the chosen elements coincide, the other two differ and share a class
    have third : ∀ a b c, a ∈ V → b ∈ V → c ∈ V → a ≠ b → a ≠ c → b ≠ c →
        a.2 = b.2 → a.2 = c.2 → ∃ p q, p ∈ V ∧ q ∈ V ∧ p ≠ q ∧ g p.2 ≠ p ∧ g q.2 ≠ q := by
      intro a b c ha hb hc hab hac hbc eab eac
      by_cases ga : g a.2 = a
      · exact ⟨b, c, hb, hc, hbc, fun h => hab (ga.symm.trans ((congrArg g eab).trans h)),
          fun h => hac (ga.symm.trans ((congrArg g eac).trans h))⟩
      · by_cases gb : g b.2 = b
        · exact ⟨a, c, ha, hc, hac, ga,
            fun h => hbc (gb.symm.trans ((congrArg g (eab.symm.trans eac)).trans h))⟩
        · exact ⟨a, b, ha, hb, hab, ga, gb⟩
    rcases nx with nx | ny <;> rcases nz with nz | nw
    · by_cases h : x = z
      · subst h
        exact third x y w hx hy hw hxy hzw (fun h => h1 ⟨rfl, h⟩) e1 e2
      · exact ⟨x, z, hx, hz, h, nx, nz⟩
    · by_cases h : x = w
      · subst h
        exact third x y z hx hy hz hxy (Ne.symm hzw) (fun h => h2 ⟨rfl, h⟩) e1 e2.symm
      · exact ⟨x, w, hx, hw, h, nx, nw⟩
    · by_cases h : y = z
      · subst h
        exact third y x w hy hx hw (Ne.symm hxy) hzw (fun h => h2 ⟨h, rfl⟩) e1.symm e2
      · exact ⟨y, z, hy, hz, h, ny, nz⟩
    · by_cases h : y = w
      · subst h
        exact third y x z hy hx hz (Ne.symm hxy) (Ne.symm hzw) (fun h => h1 ⟨h, rfl⟩) e1.symm e2.symm
      · exact ⟨y, w, hy, hw, h, ny, nw⟩
  obtain ⟨p, q, hp, hq', hne, gp, gq⟩ := key
  have := length_add hq [p, q] (by simpa using hne) (by
    intro e he
    rcases List.mem_cons.1 he with h | h
    · subst h; exact ⟨hp, gp⟩
    · obtain rfl := List.mem_singleton.1 h
      exact ⟨hq', gq⟩)
  simpa using this

theorem lab_ext {k : Nat} {x y : Lab β (k+1)} (h1 : x.1 = y.1) (h2 : x.2 = y.2) : x = y :=
  Prod.ext h1 h2

/-- A colour that keeps two pairs, or else joins two fat classes. -/
theorem two_tail {k i : Nat} {V : List (Lab β (k+1))} {Q : List (Lab β k)}
    {g : Lab β k → Lab β (k+1)} (hq : Quot k V Q g) (h : Two (k+1) (i+1) V) :
    Two k i Q ∨ One k i (Q.filter (fun b => decide (Fat V b))) := by
  obtain ⟨x, y, z, w, hx, hy, hz, hw, ⟨a1, b1⟩, ⟨a2, b2⟩, h1, h2⟩ := h
  have mq : ∀ {t}, t ∈ V → t.2 ∈ Q := fun {t} ht => (hq.mem _).2 ⟨t, ht, rfl⟩
  have fat : ∀ {s t}, s ∈ V → t ∈ V → s ≠ t → s.2 = t.2 →
      s.2 ∈ Q.filter (fun b => decide (Fat V b)) := fun {s t} hs ht hne he =>
    List.mem_filter.2 ⟨mq hs, by simpa using ⟨s, t, hs, ht, hne, rfl, he.symm⟩⟩
  by_cases c1 : x.2 = z.2 ∧ y.2 = w.2
  · have hne : x.1 ≠ z.1 := fun h =>
      h1 ⟨lab_ext h c1.1, lab_ext (a1.symm.trans (h.trans a2)) c1.2⟩
    exact Or.inr ⟨x.2, y.2, fat hx hz (fun h => hne (congrArg (fun t => t.1) h)) c1.1,
      fat hy hw (fun h => hne (a1.trans ((congrArg (fun t => t.1) h).trans a2.symm))) c1.2, b1⟩
  · by_cases c2 : x.2 = w.2 ∧ y.2 = z.2
    · have hne : x.1 ≠ w.1 := fun h =>
        h2 ⟨lab_ext h c2.1, lab_ext (a1.symm.trans (h.trans a2.symm)) c2.2⟩
      exact Or.inr ⟨x.2, y.2, fat hx hw (fun h => hne (congrArg (fun t => t.1) h)) c2.1,
        fat hy hz (fun h => hne (a1.trans ((congrArg (fun t => t.1) h).trans a2))) c2.2, b1⟩
    · exact Or.inl ⟨x.2, y.2, z.2, w.2, mq hx, mq hy, mq hz, mq hw, b1, b2, c1, c2⟩

/-- Lemma 1: D <= 2(|V| - k - 1), written without subtraction. -/
theorem counting (k : Nat) (V : List (Lab β k)) (hV : V ≠ []) (hn : V.Nodup)
    (all : ∀ i, i < k → One k i V) :
    cnt (fun i => Two k i V) k + 2 * (k + 1) ≤ 2 * V.length := by
  induction k with
  | zero =>
    have := List.length_pos_iff.2 hV
    simp only [cnt]; omega
  | succ k ih =>
    obtain ⟨Q, g, hq⟩ := exists_quot k V hV
    have a := ih Q (quot_ne_nil hq hV) hq.nodup (fun i hi => one_tail hq (all (i+1) (by omega)))
    have b := cnt_or k (fun i _ (h : Two (k+1) (i+1) V) => two_tail hq h)
    have c := fat_loss hq
    have d := head_loss hq (all 0 (by omega))
    have e : cnt (fun i => One k i (Q.filter (fun b => decide (Fat V b)))) k ≤
        (Q.filter (fun b => decide (Fat V b))).length - 1 := by
      have hM : Q.filter (fun b => decide (Fat V b)) ≠ [] := by
        obtain ⟨x, y, hx, hy, hne, he⟩ := all 0 (by omega)
        exact List.ne_nil_of_mem (a := x.2) (List.mem_filter.2 ⟨(hq.mem _).2 ⟨x, hx, rfl⟩, by
          simpa using ⟨x, y, hx, hy, fun h => hne (congrArg (fun t => t.1) h), rfl, he.symm⟩⟩)
      have := forest k _ hM (hq.nodup.filter _)
      omega
    simp only [cnt]
    by_cases h : Two (k+1) 0 V
    · have := head_loss_two hq h
      simp only [h, ite_true]; omega
    · simp only [h, ite_false]; omega

/-- The 2 x 2 square attains equality: k = 2, |V| = 4, both colours join two pairs. -/
theorem square_sharp : ∃ V : List (Lab Unit 2), V.Nodup ∧ V.length = 4 ∧
    cnt (fun i => Two 2 i V) 2 = 2 := by
  let p (a b : Nat) : Lab Unit 2 := (a, (b, ()))
  have ne : ∀ a b c d, (a ≠ c ∨ b ≠ d) → p a b ≠ p c d := by
    intro a b c d h e
    injection e with e1 e2
    injection e2 with e3 _
    exact h.elim (fun t => t e1) (fun t => t e3)
  refine ⟨[p 0 0, p 1 0, p 0 1, p 1 1], ?_, rfl, ?_⟩
  · simp [ne]
  · have h0 : Two 2 0 [p 0 0, p 1 0, p 0 1, p 1 1] :=
      ⟨p 0 0, p 1 0, p 0 1, p 1 1, by simp, by simp, by simp, by simp,
        ⟨by simp [p], rfl⟩, ⟨by simp [p], rfl⟩,
        fun h => ne _ _ _ _ (by simp) h.1, fun h => ne _ _ _ _ (by simp) h.1⟩
    have h1 : Two 2 1 [p 0 0, p 1 0, p 0 1, p 1 1] :=
      ⟨p 0 0, p 0 1, p 1 0, p 1 1, by simp, by simp, by simp, by simp,
        ⟨rfl, by simp [p], rfl⟩, ⟨rfl, by simp [p], rfl⟩,
        fun h => ne _ _ _ _ (by simp) h.1, fun h => ne _ _ _ _ (by simp) h.1⟩
    simp [cnt, h0, h1]

#print axioms counting
#print axioms square_sharp
end GaloisSplit.Counting
