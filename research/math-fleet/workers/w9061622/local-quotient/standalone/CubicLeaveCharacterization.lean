module

public import Init

@[expose] public section

namespace Erdos552.CubicCycleBoundary

/-- Boundary labels are hubs 0 and 1 and the four associated singletons 2–5.
A six-bit row is an adjacency row on these six labels. -/
abbrev Row := Fin 64

def entry (r : Row) (b : Fin 6) : Bool := r.val / (2 ^ b.val) % 2 = 1

def hub (c : Fin 4) : Fin 6 := if c.val % 2 = 0 then 0 else 1

def single (c : Fin 4) : Fin 6 := ⟨c.val+2, by omega⟩

def mate (c : Fin 4) : Fin 4 :=
  if c = 0 then 1 else if c = 1 then 0 else if c = 2 then 3 else 2

def incident (b : Fin 6) (c : Fin 4) : Bool := b = hub c ∨ b = single c

def walks (w : Fin 6) (r : Row) (c : Fin 4) : Nat :=
  (incident w (mate c)).toNat + (entry r (hub c)).toNat + (entry r (single c)).toNat

/-- The six-cycle forced by the two-walk equations on the boundary.
The hubs see their own two singles. The cross-single edges are 2–5 and 3–4. -/
def cycleRow (b : Fin 6) : Row :=
  if b = 0 then 20 else if b = 1 then 40 else if b = 2 then 33
  else if b = 3 then 18 else if b = 4 then 9 else 6

private theorem hub_rows : ∀ (w : Fin 6) (r : Row), w.val < 2 →
    entry r w = false → (∀ c, walks w r c = 1) → r = cycleRow w := by
  decide

private theorem boundary_rows : ∀ (w : Fin 6) (r : Row),
    entry r w = false → (∀ c, walks w r c = 1) →
    (∀ h : Fin 6, h.val < 2 → entry r h = entry (cycleRow h) w) →
    r = cycleRow w := by
  decide

/-- In any simple symmetric six-vertex boundary with unique walks to each
of the four core vertices, the entire boundary is forced to be the specified C6. -/
theorem forced_boundary (rows : Fin 6 → Row)
    (loopless : ∀ w, entry (rows w) w = false)
    (symm : ∀ v w, entry (rows v) w = entry (rows w) v)
    (unique : ∀ w c, walks w (rows w) c = 1) : ∀ w, rows w = cycleRow w := by
  intro w
  apply boundary_rows w (rows w) (loopless w) (unique w)
  intro h hh
  rw [symm w h, hub_rows h (rows h) hh (loopless h) (unique h)]

/-- A vertex missing the core must be adjacent to both hubs, and only to
those hubs in the boundary. Two singles of the same parity already share
their hub, so C4-freeness excludes seeing both of them. -/
theorem forced_silent_row : ∀ (r : Row),
    (∀ c : Fin 4, (entry r (hub c)).toNat + (entry r (single c)).toNat = 1) →
    ¬ (entry r 2 = true ∧ entry r 4 = true) →
    ¬ (entry r 3 = true ∧ entry r 5 = true) → r = 3 := by
  decide

/-- The finite boundary rows and the ordinary C4-free codegree constraints
already force the number of additional vertices to be at most one. -/
theorem at_most_one_silent {m : Nat} (boundary : Fin 6 → Row) (extra : Fin m → Row)
    (loopless : ∀ w, entry (boundary w) w = false)
    (symm : ∀ v w, entry (boundary v) w = entry (boundary w) v)
    (uniqueBoundary : ∀ w c, walks w (boundary w) c = 1)
    (uniqueExtra : ∀ x c, (entry (extra x) (hub c)).toNat +
      (entry (extra x) (single c)).toNat = 1)
    (noBoundarySquare : ∀ (x : Fin m) (h a b : Fin 6), a ≠ b →
      entry (boundary h) a = true → entry (boundary h) b = true →
      entry (extra x) a = true → entry (extra x) b = true → False)
    (noExtraSquare : ∀ x y : Fin m, x ≠ y →
      entry (extra x) 0 = true → entry (extra x) 1 = true →
      entry (extra y) 0 = true → entry (extra y) 1 = true → False) :
    m ≤ 1 := by
  have shape := forced_boundary boundary loopless symm uniqueBoundary
  have rows (x : Fin m) : extra x = 3 := by
    apply forced_silent_row (extra x) (uniqueExtra x)
    · intro h
      apply noBoundarySquare x 0 2 4 (by decide) _ _ h.1 h.2 <;>
        rw [shape] <;> decide
    · intro h
      apply noBoundarySquare x 1 3 5 (by decide) _ _ h.1 h.2 <;>
        rw [shape] <;> decide
  by_cases hm : m ≤ 1
  · exact hm
  · exfalso
    let a : Fin m := ⟨0, by omega⟩
    let b : Fin m := ⟨1, by omega⟩
    have hab : a ≠ b := by
      intro h
      have hv := congrArg Fin.val h
      change 0 = 1 at hv
      omega
    apply noExtraSquare a b hab <;> rw [rows] <;> decide

/-- Adjacency of the eleven-vertex example. Restricting to the first ten
vertices gives the other possible host. Labels 0–3 are the leave cycle,
4–5 its hubs, 6–9 its singletons and 10 the optional vertex. -/
def exampleRow : Nat → Nat
  | 0 => 82
  | 1 => 161
  | 2 => 280
  | 3 => 548
  | 4 => 1349
  | 5 => 1674
  | 6 => 529
  | 7 => 290
  | 8 => 148
  | 9 => 104
  | 10 => 48
  | _ => 0

def edge (v w : Nat) : Bool := exampleRow v / (2 ^ w) % 2 = 1

def countUpTo (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => countUpTo p n + (p n).toNat

def common (n v w : Nat) : Nat :=
  countUpTo (fun z => edge v z && edge w z) n

abbrev IsCubicCycleHost (n : Nat) : Prop :=
  (∀ v : Fin n, edge v.val v.val = false) ∧
  (∀ v w : Fin n, edge v.val w.val = edge w.val v.val ∧
    (v ≠ w → common n v.val w.val ≤ 1)) ∧
  (∀ v : Fin n, v.val < 4 → countUpTo (edge v.val) n = 3 ∧
    ∀ w : Fin n, v ≠ w → (common n v.val w.val = 0 ↔
      w.val < 4 ∧ v.val % 2 ≠ w.val % 2))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem both_orders_attained : IsCubicCycleHost 10 ∧ IsCubicCycleHost 11 := by
  decide

end Erdos552.CubicCycleBoundary

#print axioms Erdos552.CubicCycleBoundary.forced_boundary
#print axioms Erdos552.CubicCycleBoundary.forced_silent_row

#print axioms Erdos552.CubicCycleBoundary.at_most_one_silent
#print axioms Erdos552.CubicCycleBoundary.both_orders_attained

namespace Erdos552.HostCubic

variable {V : Type}

def degreeThree (E : V → V → Prop) (v : V) : Prop :=
  ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ∀ x, E v x ↔ x = a ∨ x = b ∨ x = c

def wholeLeave (E : V → V → Prop) (core : Fin 4 → V) : Prop :=
  ∀ i v, core i ≠ v → ((¬ ∃ w, E (core i) w ∧ E v w) ↔
    ∃ j : Fin 4, v = core j ∧ i.val % 2 ≠ j.val % 2)

def Injective {A B : Type} (f : A → B) : Prop := ∀ ⦃i j⦄, f i = f j → i = j

def SquareFree (E : V → V → Prop) : Prop :=
  ∀ a b x y, a ≠ b → E a x → E b x → E a y → E b y → x = y

end Erdos552.HostCubic

namespace Erdos552.HostCubic

variable {V : Type} {E : V → V → Prop}

/-- A neighbor isolated inside the open neighborhood. -/
private def unmatched (E : V → V → Prop) (v x : V) : Prop :=
  E v x ∧ ¬ ∃ w, E v w ∧ E x w

private theorem unmatched_of_single_edge
    (symm : ∀ a b, E a b → E b a) (loops : ∀ a, ¬ E a a)
    (sq : SquareFree E) (v a b c : V)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (cover : ∀ x, E v x ↔ x = a ∨ x = b ∨ x = c) (edge : E a b) :
    ∃ z, unmatched E v z ∧ ∀ w, unmatched E v w → w = z := by
  have ha : E v a := (cover a).2 (Or.inl rfl)
  have hb : E v b := (cover b).2 (Or.inr (Or.inl rfl))
  have hc : E v c := (cover c).2 (Or.inr (Or.inr rfl))
  have iso : ¬ ∃ w, E v w ∧ E c w := by
    rintro ⟨w, hw, hw'⟩
    rcases (cover w).1 hw with h | h | h <;> subst w
    · exact hbc (sq v a b c (fun e => loops a (e ▸ ha)) hb edge hc (symm _ _ hw'))
    · exact hac (sq v b a c (fun e => loops b (e ▸ hb)) ha (symm _ _ edge) hc (symm _ _ hw'))
    · exact loops _ hw'
  refine ⟨c, ⟨hc, iso⟩, ?_⟩
  rintro w ⟨hw, hnone⟩
  rcases (cover w).1 hw with rfl | rfl | rfl
  · exact False.elim (hnone ⟨b,hb,edge⟩)
  · exact False.elim (hnone ⟨a,ha,symm _ _ edge⟩)
  · rfl

private theorem parity_pigeonhole : ∀ i j k l : Fin 4,
    i.val % 2 ≠ j.val % 2 → i.val % 2 ≠ k.val % 2 → i.val % 2 ≠ l.val % 2 →
    j = k ∨ j = l ∨ k = l := by decide

private theorem core_unmatched (symm : ∀ a b, E a b → E b a)
    (loops : ∀ a, ¬ E a a) (sq : SquareFree E) (core : Fin 4 → V)
    (closed : wholeLeave E core) (degree : ∀ i, degreeThree E (core i)) (i : Fin 4) :
    ∃ z, unmatched E (core i) z ∧ ∀ w, unmatched E (core i) w → w = z := by
  classical
  obtain ⟨a,b,c,hab,hac,hbc,cover⟩ := degree i
  by_cases ab : E a b
  · exact unmatched_of_single_edge symm loops sq _ a b c hab hac hbc cover ab
  by_cases ac : E a c
  · exact unmatched_of_single_edge symm loops sq _ a c b hac hab (Ne.symm hbc)
      (fun x => by rw [cover]; grind) ac
  by_cases bc : E b c
  · exact unmatched_of_single_edge symm loops sq _ b c a hbc (Ne.symm hab) (Ne.symm hac)
      (fun x => by rw [cover]; grind) bc
  have outside (x : V) (hx : E (core i) x) (iso : ¬ ∃ w, E (core i) w ∧ E x w) :
      ∃ j, x = core j ∧ i.val % 2 ≠ j.val % 2 :=
    (closed i x (fun e => loops x (e ▸ hx))).1 iso
  have mk (x : V) (h₁ : ¬ E x a) (h₂ : ¬ E x b) (h₃ : ¬ E x c) :
      ¬ ∃ w, E (core i) w ∧ E x w := by
    rintro ⟨w,hw,hw'⟩
    rcases (cover w).1 hw with rfl | rfl | rfl
    · exact h₁ hw'
    · exact h₂ hw'
    · exact h₃ hw'
  obtain ⟨j,hj,pj⟩ := outside a ((cover a).2 (Or.inl rfl)) (mk a (loops a) ab ac)
  obtain ⟨k,hk,pk⟩ := outside b ((cover b).2 (Or.inr (Or.inl rfl)))
    (mk b (fun h => ab (symm _ _ h)) (loops b) bc)
  obtain ⟨l,hl,pl⟩ := outside c ((cover c).2 (Or.inr (Or.inr rfl)))
    (mk c (fun h => ac (symm _ _ h)) (fun h => bc (symm _ _ h)) (loops c))
  rcases parity_pigeonhole i j k l pj pk pl with rfl | rfl | rfl
  · exact False.elim (hab (hj.trans hk.symm))
  · exact False.elim (hac (hj.trans hl.symm))
  · exact False.elim (hbc (hk.trans hl.symm))

private def table (a b c d i : Fin 4) : Fin 4 :=
  if i = 0 then a else if i = 1 then b else if i = 2 then c else d

private def renumber (flip : Bool) (i : Fin 4) : Fin 4 :=
  if flip then table 0 3 2 1 i else i

private theorem renumber_inv : ∀ (b : Bool) (i : Fin 4), renumber b (renumber b i) = i := by decide
private theorem renumber_par : ∀ (b : Bool) (i : Fin 4), (renumber b i).val % 2 = i.val % 2 := by decide

private theorem normalize_table : ∀ a b c d : Fin 4,
    (∀ i, (table a b c d i).val % 2 ≠ i.val % 2) →
    (∀ i, table a b c d (table a b c d i) = i) →
    ∃ f : Bool, ∀ i, table a b c d (renumber f i) = renumber f (CubicCycleBoundary.mate i) := by
  decide

/-- A cubic core forming an entire leave four-cycle can be labelled so that
its only original edges are the opposite sides 01 and 23. -/
theorem extract_matching (symm : ∀ a b, E a b → E b a) (loops : ∀ a, ¬ E a a)
    (sq : SquareFree E) (core : Fin 4 → V) (inj : Injective core)
    (closed : wholeLeave E core) (degree : ∀ i, degreeThree E (core i)) :
    ∃ core' : Fin 4 → V, Injective core' ∧ wholeLeave E core' ∧
      (∀ i, degreeThree E (core' i)) ∧
      ∀ i j, E (core' i) (core' j) ↔ j = CubicCycleBoundary.mate i := by
  classical
  have select (i : Fin 4) : ∃ j, i.val % 2 ≠ j.val % 2 ∧ E (core i) (core j) ∧
      ∀ k : Fin 4, i.val % 2 ≠ k.val % 2 → E (core i) (core k) → k = j := by
    obtain ⟨z,hz,unique⟩ := core_unmatched symm loops sq core closed degree i
    have ne : core i ≠ z := fun h => loops z (h ▸ hz.1)
    obtain ⟨j, rfl, pj⟩ := (closed i z ne).1 hz.2
    refine ⟨j,pj,hz.1,?_⟩
    intro k pk edge
    apply inj
    apply unique
    exact ⟨edge,(closed i (core k) (fun e => pk (congrArg (fun t : Fin 4 => t.val % 2) (inj e)))).2 ⟨k,rfl,pk⟩⟩
  let m (i : Fin 4) := (select i).choose
  have spec (i : Fin 4) := (select i).choose_spec
  have par (i : Fin 4) : i.val % 2 ≠ (m i).val % 2 := (spec i).1
  have adj (i : Fin 4) : E (core i) (core (m i)) := (spec i).2.1
  have inv (i : Fin 4) : m (m i) = i :=
    ((spec (m i)).2.2 i (Ne.symm (par i)) (symm _ _ (adj i))).symm
  have equiv (i j : Fin 4) : E (core i) (core j) ↔ j = m i := by
    constructor
    · intro edge
      by_cases p : i.val % 2 ≠ j.val % 2
      · exact (spec i).2.2 j p edge
      · have q : (m i).val % 2 ≠ j.val % 2 := by have := par i; omega
        have n : core (m i) ≠ core j := fun e => q (congrArg (fun t : Fin 4 => t.val % 2) (inj e))
        have no := (closed (m i) (core j) n).2 ⟨j,rfl,q⟩
        exact False.elim (no ⟨core i,symm _ _ (adj i),symm _ _ edge⟩)
    · rintro rfl; exact adj i
  have mtab : table (m 0) (m 1) (m 2) (m 3) = m := by
    funext i
    have hi : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
    rcases hi with rfl | rfl | rfl | rfl <;> rfl
  obtain ⟨f, hf⟩ := normalize_table (m 0) (m 1) (m 2) (m 3)
    (by rw [mtab]; exact fun i => Ne.symm (par i)) (by rw [mtab]; exact inv)
  rw [mtab] at hf
  have ri : Injective (renumber f) := by
    intro i j h
    have hh := congrArg (renumber f) h
    simpa only [renumber_inv] using hh
  refine ⟨fun i => core (renumber f i), (by intro i j h; exact ri (inj h)), ?_, fun i => degree _, ?_⟩
  · intro i v hn
    rw [closed (renumber f i) v hn]
    constructor
    · rintro ⟨j, rfl, hp⟩
      exact ⟨renumber f j, congrArg core (renumber_inv f j).symm,
        by simpa only [renumber_par] using hp⟩
    · rintro ⟨j, rfl, hp⟩
      exact ⟨renumber f j,rfl,by simpa only [renumber_par] using hp⟩
  · intro i j
    rw [equiv, hf]
    exact ⟨fun h => ri h, fun h => congrArg _ h⟩

end Erdos552.HostCubic

#print axioms Erdos552.HostCubic.extract_matching

namespace Erdos552.HostCubic

open CubicCycleBoundary
variable {V : Type} {E : V → V → Prop} {core : Fin 4 → V}

/-- The six boundary labels are derived from the cubic neighborhood of the
four-cycle. The first two labels are common neighbors of opposite vertices. -/
structure CubicFrame (E : V → V → Prop) (core : Fin 4 → V) where
  boundary : Fin 6 → V
  injective : Injective boundary
  outside : ∀ b i, boundary b ≠ core i
  neighbors : ∀ i x, E (core i) x ↔ x = core (mate i) ∨
    x = boundary (hub i) ∨ x = boundary (single i)

private def side (i : Fin 4) : Fin 2 := ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩
private def first (p : Fin 2) : Fin 4 := ⟨p.val, by omega⟩
private def second (p : Fin 2) : Fin 4 := ⟨p.val + 2, by omega⟩

private theorem pair_members : ∀ (p : Fin 2) (i : Fin 4),
    side i = p ↔ i = first p ∨ i = second p := by decide
private theorem pair_facts : ∀ p : Fin 2, first p ≠ second p ∧
    side (first p) = p ∧ side (second p) = p := by decide
private theorem mates_injective : ∀ i j : Fin 4, mate i = mate j → i = j := by decide

private theorem same_side_of_neighbor (hc : Injective core) (hl : wholeLeave E core)
    {i j : Fin 4} {x : V} (hi : E (core i) x) (hj : E (core j) x) : side i = side j := by
  by_cases h : side i = side j
  · exact h
  · have diff : core i ≠ core j := fun e => h (congrArg side (hc e))
    have no := (hl i (core j) diff).mpr ⟨j, rfl, fun eq => h (Fin.ext eq)⟩
    exact False.elim (no ⟨x, hi, hj⟩)

private theorem hub_exists (hc : Injective core) (hl : wholeLeave E core) (p : Fin 2) :
    ∃ x, E (core (first p)) x ∧ E (core (second p)) x := by
  apply Classical.byContradiction
  intro h
  have diff : core (first p) ≠ core (second p) := fun e => (pair_facts p).1 (hc e)
  obtain ⟨j, eq, diffSide⟩ := (hl (first p) (core (second p)) diff).mp h
  have ej := hc eq
  have es : side (first p) = side j := (pair_facts p).2.1.trans ((pair_facts p).2.2.symm.trans (congrArg side ej))
  exact diffSide (congrArg Fin.val es)

private theorem third_neighbor {v a b : V} (d : degreeThree E v)
    (ha : E v a) (hb : E v b) (hab : a ≠ b) :
    ∃ s, s ≠ a ∧ s ≠ b ∧ ∀ x, E v x ↔ x = a ∨ x = b ∨ x = s := by
  obtain ⟨i, j, k, hij, hik, hjk, spec⟩ := d
  have pick : ∃ s, s ≠ a ∧ s ≠ b ∧ (s = i ∨ s = j ∨ s = k) := by
    rcases (spec a).mp ha with ea | ea | ea <;> rcases (spec b).mp hb with eb | eb | eb <;>
      subst a <;> subst b
    all_goals first
      | contradiction
      | exact ⟨i, by assumption, by assumption, Or.inl rfl⟩
      | exact ⟨j, by grind, by grind, Or.inr (Or.inl rfl)⟩
      | exact ⟨k, by grind, by grind, Or.inr (Or.inr rfl)⟩
  obtain ⟨s, hsa, hsb, hs⟩ := pick
  refine ⟨s, hsa, hsb, ?_⟩
  have ea := (spec a).mp ha
  have eb := (spec b).mp hb
  intro x
  rw [spec]
  grind

private def front (p : Fin 2) : Fin 6 := ⟨p.val, by omega⟩

private def selectBoundary (H : Fin 2 → V) (S : Fin 4 → V) (b : Fin 6) : V :=
  if h : b.val < 2 then H ⟨b.val,h⟩ else S ⟨b.val-2,by omega⟩

private theorem select_front (H : Fin 2 → V) (S : Fin 4 → V) (p : Fin 2) :
    selectBoundary H S (front p) = H p := by simp [selectBoundary, front, p.isLt]

private theorem select_single (H : Fin 2 → V) (S : Fin 4 → V) (i : Fin 4) :
    selectBoundary H S (single i) = S i := by simp [selectBoundary, single, show ¬ (i.val + 2 < 2) by omega]

private theorem index_cases : ∀ b : Fin 6, (∃ p : Fin 2, b = front p) ∨
    (∃ i : Fin 4, b = single i) := by decide
private theorem hub_front : ∀ i : Fin 4, hub i = front (side i) := by decide
private theorem incident_front : ∀ (p : Fin 2) (i : Fin 4), incident (front p) i = true ↔ side i = p := by decide
private theorem incident_single : ∀ i j : Fin 4, incident (single i) j = true ↔ j = i := by decide
private theorem distinguish : ∀ a b : Fin 6, (∀ i : Fin 4, (incident a i = true ↔ incident b i = true)) → a = b := by decide

/-- A labeled cycle is the only graph input. The six exterior labels and
all their distinctness and adjacency properties are consequences. -/
theorem frame_exists (hc : Injective core) (hl : wholeLeave E core)
    (square : SquareFree E) (degree : ∀ i, degreeThree E (core i))
    (matching : ∀ i j, E (core i) (core j) ↔ j = mate i) : Nonempty (CubicFrame E core) := by
  let H (p : Fin 2) := Classical.choose (hub_exists hc hl p)
  have Hspec (p : Fin 2) : E (core (first p)) (H p) ∧ E (core (second p)) (H p) :=
    Classical.choose_spec (hub_exists hc hl p)
  have Hi (p : Fin 2) (i : Fin 4) : E (core i) (H p) ↔ side i = p := by
    constructor
    · intro h
      exact (same_side_of_neighbor hc hl h (Hspec p).1).trans (pair_facts p).2.1
    · intro e
      rcases (pair_members p i).mp e with rfl | rfl
      · exact (Hspec p).1
      · exact (Hspec p).2
  have Hout (p : Fin 2) (k : Fin 4) : H p ≠ core k := by
    intro e
    have hs := Hspec p
    rw [e] at hs
    have h1 := (matching _ _).mp hs.1
    have h2 := (matching _ _).mp hs.2
    exact (pair_facts p).1 (mates_injective _ _ (h1.symm.trans h2))
  have three (i : Fin 4) := third_neighbor (degree i) ((matching i _).mpr rfl)
    ((Hi (side i) i).mpr rfl) (Ne.symm (Hout _ _))
  let S (i : Fin 4) := Classical.choose (three i)
  have Sspec (i : Fin 4) := Classical.choose_spec (three i)
  change ∀ i, S i ≠ core (mate i) ∧ S i ≠ H (side i) ∧
    ∀ x, E (core i) x ↔ x = core (mate i) ∨ x = H (side i) ∨ x = S i at Sspec
  have Sedge (i : Fin 4) : E (core i) (S i) := ((Sspec i).2.2 _).mpr (Or.inr (Or.inr rfl))
  have Sout (i k : Fin 4) : S i ≠ core k := by
    intro e
    have se := Sedge i
    rw [e] at se
    exact (Sspec i).1 (e.trans (congrArg core ((matching i k).mp se)))
  have Si (k i : Fin 4) : E (core i) (S k) ↔ i = k := by
    constructor
    · intro h
      by_cases ik : i = k
      · exact ik
      · have sideEq := same_side_of_neighbor hc hl h (Sedge k)
        have sneq : core i ≠ core k := fun e => ik (hc e)
        have e := square (core i) (core k) (S k) (H (side k)) sneq h (Sedge k)
          ((Hi (side k) i).mpr sideEq) ((Hi (side k) k).mpr rfl)
        exact False.elim ((Sspec k).2.1 e)
    · intro e
      simpa only [e] using Sedge k
  let B := selectBoundary H S
  have inc (b : Fin 6) (i : Fin 4) : E (core i) (B b) ↔ incident b i = true := by
    rcases index_cases b with ⟨p,rfl⟩ | ⟨k,rfl⟩
    · exact (show E (core i) (selectBoundary H S (front p)) ↔ _ by
        rw [select_front, Hi, incident_front])
    · exact (show E (core i) (selectBoundary H S (single k)) ↔ _ by
        rw [select_single, Si, incident_single])
  refine ⟨{ boundary := B, injective := ?_, outside := ?_, neighbors := ?_ }⟩
  · intro a b e
    apply distinguish a b
    intro i
    rw [← inc, ← inc, e]
  · intro b i
    rcases index_cases b with ⟨p,rfl⟩ | ⟨k,rfl⟩
    · change selectBoundary H S (front p) ≠ core i
      rw [select_front]
      exact Hout p i
    · change selectBoundary H S (single k) ≠ core i
      rw [select_single]
      exact Sout k i
  · intro i x
    change E (core i) x ↔ x = core (mate i) ∨ x = selectBoundary H S (hub i) ∨ x = selectBoundary H S (single i)
    rw [hub_front, select_front, select_single]
    exact (Sspec i).2.2 x

end Erdos552.HostCubic

#print axioms Erdos552.HostCubic.frame_exists

namespace Erdos552.HostCubic

open CubicCycleBoundary
variable {V : Type} {E : V → V → Prop} {core : Fin 4 → V}

private def pack (a b c d e f : Bool) : Row :=
  ⟨(a.toNat+2*b.toNat+4*c.toNat+8*d.toNat+16*e.toNat+32*f.toNat)%64,
    Nat.mod_lt _ (by decide)⟩

private theorem unpack : ∀ a b c d e f : Bool,
    entry (pack a b c d e f) 0 = a ∧ entry (pack a b c d e f) 1 = b ∧
    entry (pack a b c d e f) 2 = c ∧ entry (pack a b c d e f) 3 = d ∧
    entry (pack a b c d e f) 4 = e ∧ entry (pack a b c d e f) 5 = f := by decide

private def encode (f : Fin 6 → Bool) : Row := pack (f 0) (f 1) (f 2) (f 3) (f 4) (f 5)

private theorem encode_spec (f : Fin 6 → Bool) (b : Fin 6) : entry (encode f) b = f b := by
  have h := unpack (f 0) (f 1) (f 2) (f 3) (f 4) (f 5)
  have all : ∀ b : Fin 6, b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 := by decide
  rcases all b with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact h.1 | exact h.2.1 | exact h.2.2.1 | exact h.2.2.2.1 | exact h.2.2.2.2.1 | exact h.2.2.2.2.2

private theorem hsDifferent : ∀ i : Fin 4, hub i ≠ single i := by decide
private theorem incident_labels : ∀ b i, incident b i = true ↔ b = hub i ∨ b = single i := by decide
private theorem uniqueBits : ∀ a b c : Bool,
    (a = true ∨ b = true ∨ c = true) → ¬ (a = true ∧ b = true) →
    ¬ (a = true ∧ c = true) → ¬ (b = true ∧ c = true) →
    a.toNat + b.toNat + c.toNat = 1 := by decide

/-- Every edge among the six boundary vertices, and every edge from a
vertex beyond the frame to that boundary, agrees with the explicit model. -/
theorem frame_edge_shape (F : CubicFrame E core) (hl : wholeLeave E core)
    (loopless : ∀ v, ¬ E v v) (symm : ∀ v w, E v w → E w v) (square : SquareFree E) :
    (∀ b d, E (F.boundary b) (F.boundary d) ↔ entry (cycleRow b) d = true) ∧
    (∀ x, (∀ i, x ≠ core i) → (∀ b, x ≠ F.boundary b) →
      ∀ d : Fin 6, E x (F.boundary d) ↔ d.val < 2) := by
  classical
  let bits (x : V) (b : Fin 6) := decide (E x (F.boundary b))
  let row (x : V) := encode (bits x)
  have rowSpec (x : V) (b : Fin 6) : entry (row x) b = true ↔ E x (F.boundary b) := by
    change entry (encode (bits x)) b = true ↔ _
    rw [encode_spec]
    exact Iff.of_eq decide_eq_true_eq
  have meet (x : V) (out : ∀ i, x ≠ core i) (i : Fin 4) : ∃ w, E (core i) w ∧ E x w := by
    apply Classical.byContradiction
    intro h
    obtain ⟨j, e, _⟩ := (hl i x (Ne.symm (out i))).mp h
    exact out j e
  have count (x : V) (out : ∀ i, x ≠ core i) (i : Fin 4) :
      (decide (E x (core (mate i)))).toNat + (entry (row x) (hub i)).toNat +
        (entry (row x) (single i)).toNat = 1 := by
    have A := (F.neighbors i (core (mate i))).mpr (Or.inl rfl)
    have B := (F.neighbors i (F.boundary (hub i))).mpr (Or.inr (Or.inl rfl))
    have C := (F.neighbors i (F.boundary (single i))).mpr (Or.inr (Or.inr rfl))
    have sq := square (core i) x
    apply uniqueBits
    · obtain ⟨w, hw, hx⟩ := meet x out i
      rcases (F.neighbors i w).mp hw with rfl | rfl | rfl
      · exact Or.inl (decide_eq_true hx)
      · exact Or.inr (Or.inl ((rowSpec _ _).mpr hx))
      · exact Or.inr (Or.inr ((rowSpec _ _).mpr hx))
    · rintro ⟨ha,hb⟩
      exact F.outside (hub i) (mate i) (sq _ _ (Ne.symm (out i)) B ((rowSpec _ _).mp hb) A (of_decide_eq_true ha))
    · rintro ⟨ha,hc⟩
      exact F.outside (single i) (mate i) (sq _ _ (Ne.symm (out i)) C ((rowSpec _ _).mp hc) A (of_decide_eq_true ha))
    · rintro ⟨hb,hc⟩
      exact hsDifferent i (F.injective (sq _ _ (Ne.symm (out i)) B ((rowSpec _ _).mp hb) C ((rowSpec _ _).mp hc)))
  have incidence (b : Fin 6) (i : Fin 4) : decide (E (F.boundary b) (core i)) = incident b i := by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq, incident_labels]
    constructor
    · intro h
      rcases (F.neighbors i _).mp (symm _ _ h) with e | e | e
      · exact False.elim (F.outside _ _ e)
      · exact Or.inl (F.injective e)
      · exact Or.inr (F.injective e)
    · intro h
      apply symm
      apply (F.neighbors i _).mpr
      rcases h with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
  let boundaryRow (b : Fin 6) := row (F.boundary b)
  have shape : ∀ b, boundaryRow b = cycleRow b := by
    apply forced_boundary
    · intro w
      apply Bool.eq_false_iff.mpr
      intro h
      exact loopless _ ((rowSpec _ _).mp h)
    · intro b c
      exact Bool.eq_iff_iff.mpr (((rowSpec _ _).trans ⟨symm _ _, symm _ _⟩).trans (rowSpec _ _).symm)
    · intro b i
      have h := count (F.boundary b) (F.outside b) i
      rw [incidence] at h
      exact h
  have extraShape (x : V) (oc : ∀ i, x ≠ core i) (ob : ∀ b, x ≠ F.boundary b) : row x = 3 := by
    apply forced_silent_row
    · intro i
      have nope : ¬ E x (core (mate i)) := by
        intro h
        rcases (F.neighbors _ _).mp (symm _ _ h) with e | e | e
        · exact oc _ e
        · exact ob _ e
        · exact ob _ e
      simpa only [decide_eq_false nope, Bool.toNat_false, Nat.zero_add] using count x oc i
    · rintro ⟨ha,hb⟩
      have h24 := square x (F.boundary 0) (F.boundary 2) (F.boundary 4) (ob _)
        ((rowSpec _ _).mp ha) ((rowSpec _ _).mp (show entry (boundaryRow 0) 2 = true by rw [shape]; decide))
        ((rowSpec _ _).mp hb) ((rowSpec _ _).mp (show entry (boundaryRow 0) 4 = true by rw [shape]; decide))
      exact (show (2 : Fin 6) ≠ 4 by decide) (F.injective h24)
    · rintro ⟨ha,hb⟩
      have h35 := square x (F.boundary 1) (F.boundary 3) (F.boundary 5) (ob _)
        ((rowSpec _ _).mp ha) ((rowSpec _ _).mp (show entry (boundaryRow 1) 3 = true by rw [shape]; decide))
        ((rowSpec _ _).mp hb) ((rowSpec _ _).mp (show entry (boundaryRow 1) 5 = true by rw [shape]; decide))
      exact (show (3 : Fin 6) ≠ 5 by decide) (F.injective h35)
  constructor
  · intro b d
    exact ((rowSpec _ _).symm.trans (show entry (boundaryRow b) d = true ↔ _ by rw [shape]))
  · intro x oc ob d
    have extraBits : ∀ b : Fin 6, entry 3 b = true ↔ b.val < 2 := by decide
    rw [← rowSpec, extraShape x oc ob]
    exact extraBits d

/-- At most one host vertex lies outside both the cycle and its boundary. -/
theorem outside_unique (F : CubicFrame E core) (hl : wholeLeave E core)
    (loopless : ∀ v, ¬ E v v) (symm : ∀ v w, E v w → E w v) (square : SquareFree E)
    (u v : V) (uc : ∀ i, u ≠ core i) (ub : ∀ b, u ≠ F.boundary b)
    (vc : ∀ i, v ≠ core i) (vb : ∀ b, v ≠ F.boundary b) : u = v := by
  have extra := (frame_edge_shape F hl loopless symm square).2
  have hubsDistinct : F.boundary 0 ≠ F.boundary 1 := fun e => (show (0 : Fin 6) ≠ 1 by decide) (F.injective e)
  apply square (F.boundary 0) (F.boundary 1) u v hubsDistinct
  · exact symm _ _ ((extra u uc ub 0).mpr (by decide))
  · exact symm _ _ ((extra u uc ub 1).mpr (by decide))
  · exact symm _ _ ((extra v vc vb 0).mpr (by decide))
  · exact symm _ _ ((extra v vc vb 1).mpr (by decide))

end Erdos552.HostCubic

#print axioms Erdos552.HostCubic.outside_unique

#print axioms Erdos552.HostCubic.frame_edge_shape

namespace Erdos552.HostCubic

/-- Counting the four core vertices, the six distinct boundary vertices, and
at most one additional vertex determines the order of the host. -/
theorem order_from_frame {n : Nat} (core : Fin 4 → Fin n) (boundary : Fin 6 → Fin n)
    (hc : Injective core) (hb : Injective boundary)
    (disjoint : ∀ i j, core i ≠ boundary j)
    (unique : ∀ u v : Fin n, (∀ i, u ≠ core i) → (∀ j, u ≠ boundary j) →
      (∀ i, v ≠ core i) → (∀ j, v ≠ boundary j) → u = v) :
    n = 10 ∨ n = 11 := by
  let names := (List.finRange 4).map core ++ (List.finRange 6).map boundary
  have nodup : names.Nodup := by
    apply List.nodup_append.mpr
    refine ⟨List.Pairwise.map core (fun i j hij e => hij (hc e)) (List.nodup_finRange _),
      List.Pairwise.map boundary (fun i j hij e => hij (hb e)) (List.nodup_finRange _), ?_⟩
    intro a ha b hbb
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hbb
    exact disjoint i j
  have ten : names.length = 10 := by simp [names]
  have lower := nodup.length_le_of_subset (l₂ := List.finRange n) (fun {_} _ => List.mem_finRange _)
  rw [List.length_finRange, ten] at lower
  have outside (v : Fin n) (hv : v ∉ names) : (∀ i, v ≠ core i) ∧ (∀ j, v ≠ boundary j) := by
    constructor
    · intro i eq
      apply hv
      exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨i, List.mem_finRange _, eq.symm⟩))
    · intro j eq
      apply hv
      exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨j, List.mem_finRange _, eq.symm⟩))
  by_cases ex : ∃ x : Fin n, x ∉ names
  · obtain ⟨x, hx⟩ := ex
    have covers : List.finRange n ⊆ x :: names := by
      intro v _
      by_cases hv : v ∈ names
      · exact List.mem_cons.mpr (.inr hv)
      · exact List.mem_cons.mpr (.inl (unique v x (outside v hv).1 (outside v hv).2
          (outside x hx).1 (outside x hx).2))
    have upper := (List.nodup_finRange n).length_le_of_subset covers
    simp only [List.length_finRange, List.length_cons, ten] at upper
    omega
  · have covers : List.finRange n ⊆ names := by
      intro v _
      apply Classical.byContradiction
      intro hv
      exact ex ⟨v, hv⟩
    have upper := (List.nodup_finRange n).length_le_of_subset covers
    rw [List.length_finRange, ten] at upper
    omega

end Erdos552.HostCubic

#print axioms Erdos552.HostCubic.order_from_frame

namespace Erdos552.HostCubic

/-- If one entire component of the common-neighbor leave of a finite simple
C4-free graph is a cycle of four vertices of host degree three, the graph
has exactly ten or eleven vertices. No conditions on its other vertices or
on its other leave components are required. -/
theorem cubic_leave_cycle_order {n : Nat} (E : Fin n → Fin n → Prop)
    (symm : ∀ a b, E a b → E b a) (loopless : ∀ a, ¬ E a a) (square : SquareFree E)
    (core : Fin 4 → Fin n) (inj : Injective core) (closed : wholeLeave E core)
    (degree : ∀ i, degreeThree E (core i)) : n = 10 ∨ n = 11 := by
  obtain ⟨c, hc, hl, hd, hm⟩ := extract_matching symm loopless square core inj closed degree
  obtain ⟨frame⟩ := frame_exists hc hl square hd hm
  exact order_from_frame c frame.boundary hc frame.injective (fun i j => Ne.symm (frame.outside j i))
    (outside_unique frame hl loopless symm square)

end Erdos552.HostCubic

#print axioms Erdos552.HostCubic.cubic_leave_cycle_order

namespace Erdos552.HostCubic

open CubicCycleBoundary
variable {V : Type} {E : V → V → Prop} {core : Fin 4 → V}

/-- The exterior of the named frame contains zero or one vertex. This
chooses its optional label from actual host vertices. -/
theorem extra_label (F : CubicFrame E core) (hl : wholeLeave E core)
    (loopless : ∀ v, ¬ E v v) (symm : ∀ v w, E v w → E w v) (square : SquareFree E) :
    ∃ extra : Option V, ∀ v, extra = some v ↔
      (∀ i, v ≠ core i) ∧ (∀ b, v ≠ F.boundary b) := by
  classical
  by_cases h : ∃ x, (∀ i, x ≠ core i) ∧ (∀ b, x ≠ F.boundary b)
  · obtain ⟨x, xc, xb⟩ := h
    refine ⟨some x, fun v => ⟨?_, ?_⟩⟩
    · intro e
      have ex := Option.some.inj e
      subst v
      exact ⟨xc,xb⟩
    · rintro ⟨vc,vb⟩
      exact congrArg some (outside_unique F hl loopless symm square x v xc xb vc vb)
  · refine ⟨none, fun v => ?_⟩
    constructor
    · intro e
      cases e
    · exact fun e => False.elim (h ⟨v,e⟩)

private theorem incident_iff : ∀ b i, incident b i = true ↔ b = hub i ∨ b = single i := by decide

/-- Core–boundary incidence computed from the frame with no exterior
adjacency assumptions. -/
theorem frame_incidence (F : CubicFrame E core) (i : Fin 4) (b : Fin 6) :
    E (core i) (F.boundary b) ↔ incident b i = true := by
  rw [F.neighbors, incident_iff]
  constructor
  · rintro (e | e | e)
    · exact False.elim (F.outside _ _ e)
    · exact Or.inl (F.injective e)
    · exact Or.inr (F.injective e)
  · rintro (rfl | rfl)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)

end Erdos552.HostCubic

#print axioms Erdos552.HostCubic.extra_label
#print axioms Erdos552.HostCubic.frame_incidence

namespace Erdos552.HostCubic

open CubicCycleBoundary

/-- A bijective labeling of the graph by one of the explicitly tabulated models. -/
def IsModel {V : Type} (E : V → V → Prop) (n : Nat) : Prop :=
  ∃ f : Fin n → V, Injective f ∧ (∀ v, ∃ i, f i = v) ∧
    ∀ i j, E (f i) (f j) ↔ edge i.val j.val = true

/-- The adjacency and coverage data on the four core vertices, six boundary
vertices and the optional vertex outside their union. -/
structure LabelledModel {V : Type} (E : V → V → Prop) where
  core : Fin 4 → V
  boundary : Fin 6 → V
  extra : Option V
  core_inj : Injective core
  boundary_inj : Injective boundary
  apart : ∀ i b, core i ≠ boundary b
  extra_core : ∀ v, extra = some v → ∀ i, v ≠ core i
  extra_boundary : ∀ v, extra = some v → ∀ b, v ≠ boundary b
  cover : ∀ v, (∃ i, v = core i) ∨ (∃ b, v = boundary b) ∨ extra = some v
  core_edges : ∀ i j, E (core i) (core j) ↔ j = mate i
  incidence : ∀ i b, E (core i) (boundary b) ↔ incident b i = true
  boundary_edges : ∀ a b, E (boundary a) (boundary b) ↔ entry (cycleRow a) b = true
  extra_core_edges : ∀ v, extra = some v → ∀ i, ¬ E v (core i)
  extra_boundary_edges : ∀ v, extra = some v → ∀ b, E v (boundary b) ↔ b.val < 2

end Erdos552.HostCubic

namespace Erdos552.HostCubic

/-- A cubic component of the common-neighbor leave determines all vertices
and all adjacency in the host. The host vertex type need not be assumed finite. -/
theorem cubic_model_alignment {V : Type} (E : V → V → Prop)
    (symm : ∀ a b, E a b → E b a) (loopless : ∀ a, ¬ E a a) (sq : SquareFree E)
    (core : Fin 4 → V) (inj : Injective core) (closed : wholeLeave E core)
    (deg : ∀ i, degreeThree E (core i)) : Nonempty (LabelledModel E) := by
  classical
  obtain ⟨c,hc,hl,hd,hm⟩ := extract_matching symm loopless sq core inj closed deg
  obtain ⟨F⟩ := frame_exists hc hl sq hd hm
  obtain ⟨extra,he⟩ := extra_label F hl loopless symm sq
  obtain ⟨boundaryShape,extraShape⟩ := frame_edge_shape F hl loopless symm sq
  refine ⟨⟨c, F.boundary, extra, hc, F.injective, (fun i b => Ne.symm (F.outside b i)),
    (fun v hv => ((he v).mp hv).1), (fun v hv => ((he v).mp hv).2), ?_, hm,
    frame_incidence F, boundaryShape, ?_, ?_⟩⟩
  · intro v
    by_cases a : ∃ i, v = c i
    · exact Or.inl a
    by_cases b : ∃ j, v = F.boundary j
    · exact Or.inr (Or.inl b)
    exact Or.inr (Or.inr ((he v).mpr ⟨fun i h => a ⟨i,h⟩,fun j h => b ⟨j,h⟩⟩))
  · intro x hx i edge
    obtain ⟨xc,xb⟩ := (he x).mp hx
    rcases (F.neighbors i x).mp (symm _ _ edge) with eq | eq | eq
    · exact xc _ eq
    · exact xb _ eq
    · exact xb _ eq
  · intro x hx b
    obtain ⟨xc,xb⟩ := (he x).mp hx
    exact extraShape x xc xb b

end Erdos552.HostCubic

#print axioms Erdos552.HostCubic.cubic_model_alignment

namespace Erdos552.HostCubic

open CubicCycleBoundary

variable {V : Type} {E : V → V → Prop}

/-- A name in the eleven-vertex ambient example. The last name may be absent. -/
private inductive Name where
  | core (i : Fin 4)
  | boundary (b : Fin 6)
  | extra
  deriving DecidableEq

private def code : Name → Nat
  | .core i => i.val
  | .boundary b => 4 + b.val
  | .extra => 10

private def decode (n : Nat) : Name :=
  if ha : n < 4 then .core ⟨n,ha⟩
  else if hb : n < 10 then .boundary ⟨n-4,by omega⟩
  else .extra

private theorem code_decode : ∀ i : Fin 11, code (decode i.val) = i.val := by decide

private theorem decode_code (t : Name) : decode (code t) = t := by
  cases t with
  | core i => exact (by decide : ∀ i : Fin 4, decode (code (.core i)) = .core i) i
  | boundary b => exact (by decide : ∀ b : Fin 6, decode (code (.boundary b)) = .boundary b) b
  | extra => rfl

private def vertex (s : LabelledModel E) (z : V) : Name → V
  | .core i => s.core i
  | .boundary b => s.boundary b
  | .extra => z

private def valid (s : LabelledModel E) (z : V) : Name → Prop
  | .core _ | .boundary _ => True
  | .extra => s.extra = some z

private theorem vertex_inj (s : LabelledModel E) (z : V) (a b : Name)
    (ha : valid s z a) (hb : valid s z b) (h : vertex s z a = vertex s z b) : a = b := by
  cases a with
  | core i =>
    cases b with
    | core j => exact congrArg Name.core (s.core_inj h)
    | boundary b => exact False.elim (s.apart i b h)
    | extra => exact False.elim (s.extra_core z hb i h.symm)
  | boundary a =>
    cases b with
    | core j => exact False.elim (s.apart j a h.symm)
    | boundary b => exact congrArg Name.boundary (s.boundary_inj h)
    | extra => exact False.elim (s.extra_boundary z hb a h.symm)
  | extra =>
    cases b with
    | core j => exact False.elim (s.extra_core z ha j h)
    | boundary b => exact False.elim (s.extra_boundary z ha b h)
    | extra => rfl

private theorem core_table : ∀ i j : Fin 4,
    j = mate i ↔ edge i.val j.val = true := by decide
private theorem incidence_table : ∀ (i : Fin 4) (b : Fin 6),
    incident b i = true ↔ edge i.val (4 + b.val) = true := by decide
private theorem reverse_incidence_table : ∀ (i : Fin 4) (b : Fin 6),
    incident b i = true ↔ edge (4 + b.val) i.val = true := by decide
private theorem boundary_table : ∀ a b : Fin 6,
    entry (cycleRow a) b = true ↔ edge (4 + a.val) (4 + b.val) = true := by decide
private theorem core_extra_table : ∀ i : Fin 4,
    edge i.val 10 = false ∧ edge 10 i.val = false := by decide
private theorem boundary_extra_table : ∀ b : Fin 6,
    (b.val < 2 ↔ edge (4 + b.val) 10 = true) ∧
    (b.val < 2 ↔ edge 10 (4 + b.val) = true) := by decide

private theorem vertex_edges (s : LabelledModel E) (symm : ∀ x y, E x y → E y x)
    (loops : ∀ x, ¬ E x x) (z : V) (a b : Name) (ha : valid s z a) (hb : valid s z b) :
    E (vertex s z a) (vertex s z b) ↔ edge (code a) (code b) = true := by
  have swap (v w : V) : E v w ↔ E w v := ⟨symm _ _,symm _ _⟩
  cases a with
  | core i =>
    cases b with
    | core j => exact (s.core_edges i j).trans (core_table i j)
    | boundary b => exact (s.incidence i b).trans (incidence_table i b)
    | extra =>
      change E (s.core i) z ↔ edge i.val 10 = true
      rw [(core_extra_table i).1]
      exact ⟨fun h => False.elim (s.extra_core_edges z hb i (symm _ _ h)), fun hf => by cases hf⟩
  | boundary a =>
    cases b with
    | core j => exact (swap _ _).trans ((s.incidence j a).trans (reverse_incidence_table j a))
    | boundary b => exact (s.boundary_edges a b).trans (boundary_table a b)
    | extra => exact (swap _ _).trans ((s.extra_boundary_edges z hb a).trans (boundary_extra_table a).1)
  | extra =>
    cases b with
    | core j =>
      change E z (s.core j) ↔ edge 10 j.val = true
      rw [(core_extra_table j).2]
      exact ⟨fun h => False.elim (s.extra_core_edges z ha j h), fun hf => by cases hf⟩
    | boundary b => exact (s.extra_boundary_edges z ha b).trans (boundary_extra_table b).2
    | extra =>
      change E z z ↔ edge 10 10 = true
      exact ⟨fun h => False.elim (loops z h), fun h => False.elim ((by decide : edge 10 10 ≠ true) h)⟩

private theorem assemble (s : LabelledModel E) (symm : ∀ x y, E x y → E y x)
    (loops : ∀ x, ¬ E x x) (z : V) (n : Nat) (hn : n ≤ 11)
    (range : ∀ t, code t < n ↔ valid s z t) (unique : ∀ v, s.extra = some v → v = z) :
    IsModel E n := by
  let f (i : Fin n) := vertex s z (decode i.val)
  have ident (i : Fin n) : code (decode i.val) = i.val :=
    code_decode ⟨i.val, Nat.lt_of_lt_of_le i.isLt hn⟩
  have eligible (i : Fin n) : valid s z (decode i.val) :=
    (range _).1 (by rw [ident i]; exact i.isLt)
  refine ⟨f,?_,?_,?_⟩
  · intro i j h
    apply Fin.ext
    have eq := congrArg code (vertex_inj s z _ _ (eligible i) (eligible j) h)
    simpa only [ident i, ident j] using eq
  · intro v
    have find (t : Name) (h : valid s z t) (eq : vertex s z t = v) : ∃ i, f i = v := by
      refine ⟨⟨code t,(range _).2 h⟩,?_⟩
      change vertex s z (decode (code t)) = v
      rw [decode_code,eq]
    rcases s.cover v with ⟨i,rfl⟩ | ⟨b,rfl⟩ | h
    · exact find (.core i) trivial rfl
    · exact find (.boundary b) trivial rfl
    · obtain rfl := unique v h
      exact find .extra h rfl
  · intro i j
    have adj := vertex_edges s symm loops z _ _ (eligible i) (eligible j)
    simpa only [ident i, ident j] using adj

/-- The named graph is isomorphic to the tabulated ten- or eleven-vertex
model according as the optional vertex is absent or present. -/
theorem labelled_is_model (s : LabelledModel E) (symm : ∀ x y, E x y → E y x)
    (loops : ∀ x, ¬ E x x) : IsModel E 10 ∨ IsModel E 11 := by
  cases hz : s.extra with
  | none =>
    left
    apply assemble s symm loops (s.core 0) 10 (by decide)
    · intro t
      cases t with
      | core i => simp [code, valid] <;> omega
      | boundary b => simp [code, valid] <;> omega
      | extra => simp [code, valid, hz]
    · intro v h; rw [hz] at h; cases h
  | some z =>
    right
    apply assemble s symm loops z 11 (by decide)
    · intro t
      cases t with
      | core i => simp [code, valid] <;> omega
      | boundary b => simp [code, valid] <;> omega
      | extra => simp [code, valid, hz]
    · intro v h; rw [hz] at h; exact (Option.some.inj h).symm

end Erdos552.HostCubic

#print axioms Erdos552.HostCubic.labelled_is_model

namespace Erdos552.HostCubic

/-- A graph with a cubic leave-cycle component is isomorphic to one of the
two explicit 10- and 11-vertex graphs. The isomorphism is a bijection
preserving every adjacency entry of the published eleven-row table. -/
theorem cubic_leave_cycle_is_model {V : Type} (E : V → V → Prop)
    (symm : ∀ a b, E a b → E b a) (loopless : ∀ a, ¬ E a a) (sq : SquareFree E)
    (core : Fin 4 → V) (inj : Injective core) (closed : wholeLeave E core)
    (deg : ∀ i, degreeThree E (core i)) : IsModel E 10 ∨ IsModel E 11 := by
  obtain ⟨s⟩ := cubic_model_alignment E symm loopless sq core inj closed deg
  exact labelled_is_model s symm loopless

end Erdos552.HostCubic

#print axioms Erdos552.HostCubic.cubic_leave_cycle_is_model

namespace Erdos552.HostCubic
open CubicCycleBoundary

/-- Host relation represented by the published adjacency table. -/
def canonicalEdge {n : Nat} (v w : Fin n) : Prop := edge v.val w.val = true

private def initialFour {n : Nat} (h : 4 ≤ n) (i : Fin 4) : Fin n := ⟨i.val, by omega⟩

/-- The concrete 10- and 11-vertex examples satisfy the same graph predicates
as the abstract classification, including closure of the entire leave component. -/
theorem canonical_witnesses :
    (∃ c : Fin 4 → Fin 10, Injective c ∧ wholeLeave canonicalEdge c ∧ ∀ i, degreeThree canonicalEdge (c i)) ∧
    (∃ c : Fin 4 → Fin 11, Injective c ∧ wholeLeave canonicalEdge c ∧ ∀ i, degreeThree canonicalEdge (c i)) := by
  constructor
  · refine ⟨initialFour (by decide), ?_, ?_, ?_⟩
    · intro a b h
      exact Fin.ext (congrArg (fun z : Fin 10 => z.val) h)
    · unfold wholeLeave canonicalEdge
      decide
    · unfold degreeThree canonicalEdge
      set_option maxRecDepth 8192 in
      set_option maxHeartbeats 1000000 in decide
  · refine ⟨initialFour (by decide), ?_, ?_, ?_⟩
    · intro a b h
      exact Fin.ext (congrArg (fun z : Fin 11 => z.val) h)
    · unfold wholeLeave canonicalEdge
      decide
    · unfold degreeThree canonicalEdge
      set_option maxRecDepth 8192 in
      set_option maxHeartbeats 1000000 in decide

end Erdos552.HostCubic

#print axioms Erdos552.HostCubic.canonical_witnesses

namespace Erdos552.HostCubic

/-- An adjacency-preserving bijection transports the entire leave cycle
and its degree-three property, including absence of outside leave edges. -/
private theorem transport_cycle {U V : Type} {A : U → U → Prop} {E : V → V → Prop}
    (f : U → V) (inj : Injective f) (onto : ∀ v, ∃ u, f u = v)
    (edges : ∀ u w, E (f u) (f w) ↔ A u w) (c : Fin 4 → U)
    (hc : Injective c) (closed : wholeLeave A c) (deg : ∀ i, degreeThree A (c i)) :
    ∃ c' : Fin 4 → V, Injective c' ∧ wholeLeave E c' ∧ ∀ i, degreeThree E (c' i) := by
  let c' := fun i => f (c i)
  refine ⟨c', (fun ⦃i j⦄ e => hc (inj e)), ?_, ?_⟩
  · intro i v ne
    obtain ⟨w,rfl⟩ := onto v
    have different : c i ≠ w := fun eq => ne (congrArg f eq)
    have transfer : (∃ x, E (c' i) x ∧ E (f w) x) ↔ ∃ x, A (c i) x ∧ A w x := by
      constructor
      · rintro ⟨x,hi,hw⟩
        obtain ⟨a,rfl⟩ := onto x
        exact ⟨a,(edges _ _).mp hi,(edges _ _).mp hw⟩
      · rintro ⟨a,hi,hw⟩
        exact ⟨f a,(edges _ _).mpr hi,(edges _ _).mpr hw⟩
    rw [transfer, closed i w different]
    constructor
    · rintro ⟨j,h,p⟩
      exact ⟨j,congrArg f h,p⟩
    · rintro ⟨j,h,p⟩
      exact ⟨j,inj h,p⟩
  · intro i
    obtain ⟨a,b,d,hab,had,hbd,h⟩ := deg i
    refine ⟨f a,f b,f d,fun e => hab (inj e),fun e => had (inj e),fun e => hbd (inj e),?_⟩
    intro x
    obtain ⟨u,rfl⟩ := onto x
    change E (f (c i)) (f u) ↔ _
    rw [edges, h]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (e | e | e)
      · exact Or.inl (inj e)
      · exact Or.inr (Or.inl (inj e))
      · exact Or.inr (Or.inr (inj e))

/-- Both explicit models contain a cubic leave component after any relabeling. -/
theorem cubic_cycle_of_model {V : Type} {E : V → V → Prop}
    (model : IsModel E 10 ∨ IsModel E 11) :
    ∃ c : Fin 4 → V, Injective c ∧ wholeLeave E c ∧ ∀ i, degreeThree E (c i) := by
  rcases model with short | long
  · obtain ⟨f,inj,onto,edges⟩ := short
    obtain ⟨c,hc,hl,hd⟩ := canonical_witnesses.1
    exact transport_cycle f inj onto edges c hc hl hd
  · obtain ⟨f,inj,onto,edges⟩ := long
    obtain ⟨c,hc,hl,hd⟩ := canonical_witnesses.2
    exact transport_cycle f inj onto edges c hc hl hd

end Erdos552.HostCubic

#print axioms Erdos552.HostCubic.cubic_cycle_of_model

namespace Erdos552.HostCubic

/-- Complete characterization on arbitrary, possibly infinite, vertex types. -/
theorem cubic_leave_cycle_iff_model {V : Type} (E : V → V → Prop)
    (symm : ∀ a b, E a b → E b a) (loopless : ∀ a, ¬ E a a) (sq : SquareFree E) :
    (∃ c : Fin 4 → V, Injective c ∧ wholeLeave E c ∧ ∀ i, degreeThree E (c i)) ↔
      IsModel E 10 ∨ IsModel E 11 := by
  constructor
  · rintro ⟨c,hc,hl,hd⟩
    exact cubic_leave_cycle_is_model E symm loopless sq c hc hl hd
  · exact cubic_cycle_of_model

end Erdos552.HostCubic

#print axioms Erdos552.HostCubic.cubic_leave_cycle_iff_model
