import Mathlib

set_option autoImplicit false

set_option warningAsError true



namespace W868.SevenFamily

abbrev V := Fin 7
abbrev Colour := Fin 4
abbrev Subset := Fin 128

def contains (s : Subset) (v : V) : Prop := s.val.testBit v.val = true

def pairIndex (i j : Nat) : Nat :=
  let b := max i j
  b * (b - 1) / 2 + min i j

def adjacent (E : Nat) (i j : V) : Bool := i != j && E.testBit (pairIndex i j)

def paint (codes : Array Nat) (k v : V) : Colour :=
  ⟨(codes[k.val]?.getD 0 >>> (2*v.val)) % 4, Nat.mod_lt _ (by decide)⟩

def slot (w o : Nat) : V :=
  ⟨((w >>> o) % 8) % 7, Nat.mod_lt _ (by decide)⟩

def missing (w : Nat) (i : V) : Colour :=
  ⟨(w >>> (7 + 2*i.val)) % 4, Nat.mod_lt _ (by decide)⟩

def Proper (E : Nat) (codes : Array Nat) : Prop :=
  ∀ k i j : V, adjacent E i j = true → paint codes k i ≠ paint codes k j

def RowOK (E : Nat) (codes : Array Nat) (s : Subset) (w : Nat) : Prop :=
  if w.testBit 0 then
    contains s (slot w 1) ∧ contains s (slot w 4) ∧ contains s (slot w 7) ∧
    adjacent E (slot w 1) (slot w 4) = true ∧ adjacent E (slot w 1) (slot w 7) = true ∧
    adjacent E (slot w 4) (slot w 7) = true
  else
    ∀ k : V, k ≠ slot w 1 → k ≠ slot w 4 →
      ∀ v : V, contains s v → paint codes k v ≠ missing w k

instance (s : Subset) (v : V) : Decidable (contains s v) := by
  unfold contains
  infer_instance

instance (E : Nat) (c : Array Nat) : Decidable (Proper E c) := by
  unfold Proper
  infer_instance

instance (E : Nat) (c : Array Nat) (s : Subset) (w : Nat) : Decidable (RowOK E c s w) := by
  unfold RowOK
  split <;> infer_instance

def TriangleFreeOn (R : V → V → Prop) (s : Subset) : Prop :=
  ∀ i j k : V, contains s i → contains s j → contains s k → R i j → R i k → R j k → False

def HasFamily (R : V → V → Prop) : Prop :=
  ∃ f : V → V → Colour, (∀ k i j : V, R i j → f k i ≠ f k j) ∧
    ∀ s : Subset, TriangleFreeOn R s → ∃ a b : V, ∀ k : V, k ≠ a → k ≠ b →
      ∃ t : Colour, ∀ v : V, contains s v → f k v ≠ t

theorem checked_family (E : Nat) (codes rows : Array Nat) (proper : Proper E codes)
    (checked : ∀ s : Subset, RowOK E codes s (rows[s.val]?.getD 0)) :
    HasFamily (fun i j => adjacent E i j = true) := by
  refine ⟨paint codes,proper,?_⟩
  intro s free
  let w := rows[s.val]?.getD 0
  have row : RowOK E codes s w := checked s
  unfold RowOK at row
  split at row
  · obtain ⟨x,y,z,xy,xz,yz⟩ := row
    exact False.elim (free _ _ _ x y z xy xz yz)
  · exact ⟨slot w 1,slot w 4,fun k h k' => ⟨missing w k,row k h k'⟩⟩

end W868.SevenFamily

#print axioms W868.SevenFamily.checked_family


namespace W868.SevenFamily

abbrev Relation (n : Nat) := Fin n → Fin n → Bool

def bits {n : Nat} (E : Nat) (x y : Fin n) : Bool :=
  x != y && E.testBit (pairIndex x.val y.val)

def extension (n E m : Nat) (x y : Fin (n+1)) : Bool :=
  if x.val = n then
    if y.val = n then false else m.testBit y.val
  else
    if y.val = n then m.testBit x.val else bits E x y

def Represents {n : Nat} (A B : Relation n) : Prop :=
  ∃ p : Fin n → Fin n, (∀ x, ∃ y, p y = x) ∧ ∀ i j, B (p i) (p j) = A i j

theorem rep_trans {n : Nat} {A B C : Relation n} (ab : Represents A B) (bc : Represents B C) :
    Represents A C := by
  obtain ⟨p,ps,ph⟩ := ab
  obtain ⟨q,qs,qh⟩ := bc
  refine ⟨q ∘ p, ?_, fun i j => (qh (p i) (p j)).trans (ph i j)⟩
  intro x
  obtain ⟨y,rfl⟩ := qs x
  obtain ⟨z,rfl⟩ := ps y
  exact ⟨z,rfl⟩

theorem pack_bits {n : Nat} (f : Fin n → Bool) :
    ∃ m : Fin (2^n), ∀ i : Fin n, m.val.testBit i.val = f i := by
  induction n with
  | zero => exact ⟨0,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨m,correct⟩ := ih (fun i => f i.succ)
    let b : Nat := if f 0 then 1 else 0
    have small : b < 2^1 := by cases h : f 0 <;> simp [b,h]
    have val : b.testBit 0 = f 0 := by cases h : f 0 <;> simp [b,h]
    have size : 2^1 * m.val + b < 2^(n+1) := by
      have hm := m.isLt
      rw [Nat.pow_succ]
      omega
    refine ⟨⟨2^1 * m.val + b,size⟩,?_⟩
    intro i
    induction i using Fin.cases with
    | zero =>
      change (2^1*m.val+b).testBit 0 = f 0
      rw [Nat.testBit_two_pow_mul_add _ small]
      exact val
    | succ i =>
      change (2^1*m.val+b).testBit (i.val+1) = f i.succ
      rw [Nat.testBit_two_pow_mul_add _ small]
      simpa using correct i

def Covers (n count : Nat) (table : Fin count → Nat) : Prop :=
  ∀ R : Relation n, (∀ i, R i i = false) → (∀ i j, R i j = R j i) →
    ∃ k : Fin count, Represents (bits (table k)) R

theorem initial : Covers 0 1 (fun _ => 0) := by
  intro R _ _
  exact ⟨0,id,fun x => ⟨x,rfl⟩,fun i => Fin.elim0 i⟩

theorem advance {n c d : Nat} {old : Fin c → Nat} {next : Fin d → Nat}
    (prev : Covers n c old)
    (steps : ∀ k (m : Fin (2^n)), ∃ h : Fin d,
      Represents (bits (next h)) (extension n (old k) m.val)) :
    Covers (n+1) d next := by
  intro R diag sym
  obtain ⟨k,p,onto,ph⟩ := prev (fun i j => R i.castSucc j.castSucc)
    (fun i => diag i.castSucc) (fun i j => sym i.castSucc j.castSucc)
  obtain ⟨m,code⟩ := pack_bits (fun i => R ((p i).castSucc) (Fin.last n))
  obtain ⟨h,ref⟩ := steps k m
  refine ⟨h,rep_trans ref ?_⟩
  let q : Fin (n+1) → Fin (n+1) :=
    Fin.lastCases (Fin.last n) (fun i => (p i).castSucc)
  refine ⟨q,?_,?_⟩
  · intro x
    induction x using Fin.lastCases with
    | last => exact ⟨Fin.last n,by simp [q]⟩
    | cast i =>
      obtain ⟨j,rfl⟩ := onto i
      exact ⟨j.castSucc,by simp [q]⟩
  · intro x y
    induction x using Fin.lastCases with
    | last =>
      induction y using Fin.lastCases with
      | last => simpa [q,extension] using diag (Fin.last n)
      | cast j => simpa [q,extension,Nat.ne_of_lt j.isLt] using (sym (Fin.last n) ((p j).castSucc)).trans (code j).symm
    | cast i =>
      induction y using Fin.lastCases with
      | last => simpa [q,extension,Nat.ne_of_lt i.isLt] using (code i).symm
      | cast j =>
        have comparison : (i.castSucc != j.castSucc) = (i != j) :=
          Bool.eq_iff_iff.mpr (bne_iff_ne.trans ((not_congr Fin.castSucc_inj).trans bne_iff_ne.symm))
        simpa [q,extension,Nat.ne_of_lt i.isLt,Nat.ne_of_lt j.isLt,bits,comparison] using ph i j

def permAt (n w : Nat) (i : Fin (n+1)) : Fin (n+1) :=
  ⟨((w >>> (3*i.val)) % 8) % (n+1),Nat.mod_lt _ (Nat.succ_pos _)⟩

def StepOK (n old m new p inv : Nat) : Prop :=
  (∀ x : Fin (n+1), permAt n p (permAt n inv x) = x) ∧
  (∀ i j : Fin (n+1), extension n old m (permAt n p i) (permAt n p j) = bits new i j)

instance (n old m new p inv : Nat) : Decidable (StepOK n old m new p inv) := by
  unfold StepOK
  infer_instance

theorem checked_step {n old m new p inv : Nat} (ok : StepOK n old m new p inv) :
    Represents (bits new) (extension n old m) :=
  ⟨permAt n p,fun x => ⟨permAt n inv x,ok.1 x⟩,ok.2⟩

end W868.SevenFamily

#print axioms W868.SevenFamily.advance
#print axioms W868.SevenFamily.checked_step


namespace W868.NineCatalogue

open W868.SevenFamily

def HasFour {n : Nat} (R : Relation n) : Prop :=
  ∃ a b c d, R a b = true ∧ R a c = true ∧ R a d = true ∧
    R b c = true ∧ R b d = true ∧ R c d = true

def ThreeColourable {n : Nat} (R : Relation n) : Prop :=
  ∃ f : Fin n → Fin 3, ∀ i j, R i j = true → f i ≠ f j

def CoversFree (n count : Nat) (table : Fin count → Nat) : Prop :=
  ∀ R : Relation n, (∀ i, R i i = false) → (∀ i j, R i j = R j i) →
    ¬ HasFour R → ∃ k : Fin count, Represents (bits (table k)) R

def CoversOrThree (n count : Nat) (table : Fin count → Nat) : Prop :=
  ∀ R : Relation n, (∀ i, R i i = false) → (∀ i j, R i j = R j i) →
    ¬ HasFour R → ThreeColourable R ∨ ∃ k : Fin count, Represents (bits (table k)) R

theorem four_transport {n : Nat} {A B : Relation n}
    (ref : Represents A B) (h : HasFour A) : HasFour B := by
  obtain ⟨p,_,adj⟩ := ref
  obtain ⟨a,b,c,d,ab,ac,ad,bc,bd,cd⟩ := h
  exact ⟨p a,p b,p c,p d,(adj _ _).trans ab,(adj _ _).trans ac,
    (adj _ _).trans ad,(adj _ _).trans bc,(adj _ _).trans bd,(adj _ _).trans cd⟩

theorem three_transport {n : Nat} {A B : Relation n}
    (ref : Represents A B) (h : ThreeColourable A) : ThreeColourable B := by
  obtain ⟨p,onto,adj⟩ := ref
  obtain ⟨f,proper⟩ := h
  let g (x : Fin n) := Classical.choose (onto x)
  have right (x : Fin n) : p (g x) = x := Classical.choose_spec (onto x)
  refine ⟨fun x => f (g x),?_⟩
  intro x y edge
  apply proper
  rw [←adj,right,right]
  exact edge

theorem filter_coverage {n a b : Nat} {old : Fin a → Nat} {next : Fin b → Nat}
    (cover : Covers n a old)
    (filter : ∀ k, HasFour (bits (n := n) (old k)) ∨ ∃ j, next j = old k) :
    CoversFree n b next := by
  intro R diag sym free
  obtain ⟨k,ref⟩ := cover R diag sym
  rcases filter k with four | ⟨j,same⟩
  · exact False.elim (free (four_transport ref four))
  · exact ⟨j,by simpa only [same] using ref⟩

theorem extension_rep {n : Nat} (R : Relation (n+1)) (E : Nat)
    (diag : ∀ i, R i i = false) (sym : ∀ i j, R i j = R j i)
    (ref : Represents (bits E) (fun i j : Fin n => R i.castSucc j.castSucc)) :
    ∃ m : Fin (2^n), Represents (extension n E m.val) R := by
  obtain ⟨p,onto,ph⟩ := ref
  obtain ⟨m,code⟩ := pack_bits (fun i => R ((p i).castSucc) (Fin.last n))
  refine ⟨m,?_⟩
  let q : Fin (n+1) → Fin (n+1) :=
    Fin.lastCases (Fin.last n) (fun i => (p i).castSucc)
  refine ⟨q,?_,?_⟩
  · intro x
    induction x using Fin.lastCases with
    | last => exact ⟨Fin.last n,by simp [q]⟩
    | cast i =>
      obtain ⟨j,rfl⟩ := onto i
      exact ⟨j.castSucc,by simp [q]⟩
  · intro x y
    induction x using Fin.lastCases with
    | last =>
      induction y using Fin.lastCases with
      | last => simpa [q,extension] using diag (Fin.last n)
      | cast j =>
        simpa [q,extension,Nat.ne_of_lt j.isLt] using
          (sym (Fin.last n) ((p j).castSucc)).trans (code j).symm
    | cast i =>
      induction y using Fin.lastCases with
      | last => simpa [q,extension,Nat.ne_of_lt i.isLt] using (code i).symm
      | cast j =>
        have comparison : (i.castSucc != j.castSucc) = (i != j) :=
          Bool.eq_iff_iff.mpr
            (bne_iff_ne.trans ((not_congr Fin.castSucc_inj).trans bne_iff_ne.symm))
        simpa [q,extension,Nat.ne_of_lt i.isLt,Nat.ne_of_lt j.isLt,bits,comparison] using ph i j

theorem restrict_free {n : Nat} {R : Relation (n+1)} (free : ¬ HasFour R) :
    ¬ HasFour (fun i j : Fin n => R i.castSucc j.castSucc) := by
  intro ⟨a,b,c,d,edges⟩
  exact free ⟨a.castSucc,b.castSucc,c.castSucc,d.castSucc,edges⟩

theorem advance_free {n a b : Nat} {old : Fin a → Nat} {next : Fin b → Nat}
    (cover : CoversFree n a old)
    (step : ∀ k (m : Fin (2^n)), HasFour (extension n (old k) m.val) ∨
      ∃ j, Represents (bits (next j)) (extension n (old k) m.val)) :
    CoversFree (n+1) b next := by
  intro R diag sym free
  obtain ⟨k,ref⟩ := cover (fun i j => R i.castSucc j.castSucc)
    (fun i => diag i.castSucc) (fun i j => sym i.castSucc j.castSucc) (restrict_free free)
  obtain ⟨m,extended⟩ := extension_rep R (old k) diag sym ref
  rcases step k m with four | ⟨j,chosen⟩
  · exact False.elim (free (four_transport extended four))
  · exact ⟨j,rep_trans chosen extended⟩

theorem advance_terminal {n a b : Nat} {old : Fin a → Nat} {next : Fin b → Nat}
    (cover : CoversFree n a old)
    (step : ∀ k (m : Fin (2^n)), HasFour (extension n (old k) m.val) ∨
      ThreeColourable (extension n (old k) m.val) ∨
      ∃ j, Represents (bits (next j)) (extension n (old k) m.val)) :
    CoversOrThree (n+1) b next := by
  intro R diag sym free
  obtain ⟨k,ref⟩ := cover (fun i j => R i.castSucc j.castSucc)
    (fun i => diag i.castSucc) (fun i j => sym i.castSucc j.castSucc) (restrict_free free)
  obtain ⟨m,extended⟩ := extension_rep R (old k) diag sym ref
  rcases step k m with four | three | ⟨j,chosen⟩
  · exact False.elim (free (four_transport extended four))
  · exact Or.inl (three_transport extended three)
  · exact Or.inr ⟨j,rep_trans chosen extended⟩

def permAt (n w : Nat) (i : Fin (n+1)) : Fin (n+1) :=
  ⟨((w >>> (4*i.val)) % 16) % (n+1),Nat.mod_lt _ (Nat.succ_pos _)⟩

def PermutationOK (n old m new p inv : Nat) : Prop :=
  (∀ x : Fin (n+1), permAt n p (permAt n inv x) = x) ∧
  (∀ i j : Fin (n+1), extension n old m (permAt n p i) (permAt n p j) = bits new i j)

instance (n old m new p inv : Nat) : Decidable (PermutationOK n old m new p inv) := by
  unfold PermutationOK
  infer_instance

theorem checked_permutation {n old m new p inv : Nat}
    (ok : PermutationOK n old m new p inv) :
    Represents (bits new) (extension n old m) :=
  ⟨permAt n p,fun x => ⟨permAt n inv x,ok.1 x⟩,ok.2⟩

end W868.NineCatalogue

#print axioms W868.NineCatalogue.filter_coverage
#print axioms W868.NineCatalogue.advance_free
#print axioms W868.NineCatalogue.advance_terminal
#print axioms W868.NineCatalogue.checked_permutation


namespace W868.NineCatalogue

open W868.SevenFamily

def rowVertex (n w pos : Nat) : Fin (n+1) :=
  ⟨((w >>> (4*pos+2)) % 16) % (n+1),Nat.mod_lt _ (Nat.succ_pos _)⟩

def rowColour (n w : Nat) (i : Fin (n+1)) : Fin 3 :=
  ⟨((w >>> (2*i.val+2)) % 4) % 3,Nat.mod_lt _ (by decide)⟩

def rowTarget (last w : Nat) : Fin (last+1) :=
  ⟨((w >>> 2) % 16384) % (last+1),Nat.mod_lt _ (Nat.succ_pos _)⟩

def rowPermutation (w : Nat) : Nat := (w >>> 16) % 68719476736

def rowInverse (w : Nat) : Nat := w >>> 52

def RowOK (allowThree : Bool) (n old m last : Nat)
    (next : Fin (last+1) → Nat) (w : Nat) : Prop :=
  if w % 4 = 0 then
    let a := rowVertex n w 0
    let b := rowVertex n w 1
    let c := rowVertex n w 2
    let d := Fin.last n
    extension n old m a b = true ∧ extension n old m a c = true ∧
      extension n old m a d = true ∧ extension n old m b c = true ∧
      extension n old m b d = true ∧ extension n old m c d = true
  else if w % 4 = 1 then
    allowThree = true ∧ ∀ i j, extension n old m i j = true → rowColour n w i ≠ rowColour n w j
  else
    PermutationOK n old m (next (rowTarget last w)) (rowPermutation w) (rowInverse w)

instance (allowThree : Bool) (n old m last : Nat)
    (next : Fin (last+1) → Nat) (w : Nat) : Decidable (RowOK allowThree n old m last next w) := by
  unfold RowOK
  split <;> infer_instance

theorem checked_row {allowThree : Bool} {n old m last : Nat}
    {next : Fin (last+1) → Nat} {w : Nat} (ok : RowOK allowThree n old m last next w) :
    HasFour (extension n old m) ∨
      (allowThree = true ∧ ThreeColourable (extension n old m)) ∨
      ∃ j, Represents (bits (next j)) (extension n old m) := by
  unfold RowOK at ok
  split at ok
  · exact Or.inl ⟨_,_,_,_,ok⟩
  · split at ok
    · exact Or.inr (Or.inl ⟨ok.1,rowColour n w,ok.2⟩)
    · exact Or.inr (Or.inr ⟨rowTarget last w,checked_permutation ok⟩)

theorem checked_free_row {n old m last : Nat}
    {next : Fin (last+1) → Nat} {w : Nat} (ok : RowOK false n old m last next w) :
    HasFour (extension n old m) ∨
      ∃ j, Represents (bits (next j)) (extension n old m) := by
  rcases checked_row ok with h | ⟨impossible,_⟩ | h
  · exact Or.inl h
  · cases impossible
  · exact Or.inr h

theorem checked_terminal_row {n old m last : Nat}
    {next : Fin (last+1) → Nat} {w : Nat} (ok : RowOK true n old m last next w) :
    HasFour (extension n old m) ∨ ThreeColourable (extension n old m) ∨
      ∃ j, Represents (bits (next j)) (extension n old m) := by
  rcases checked_row ok with h | ⟨_,h⟩ | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

end W868.NineCatalogue

#print axioms W868.NineCatalogue.checked_free_row
#print axioms W868.NineCatalogue.checked_terminal_row


namespace W868.NineCatalogue

open W868.SevenFamily

def FilterOK (n old last : Nat) (next : Fin (last+1) → Nat) (w : Nat) : Prop :=
  if w % 4 = 0 then
    let a := rowVertex n w 0
    let b := rowVertex n w 1
    let c := rowVertex n w 2
    let d := rowVertex n w 3
    bits old a b = true ∧ bits old a c = true ∧ bits old a d = true ∧
      bits old b c = true ∧ bits old b d = true ∧ bits old c d = true
  else next (rowTarget last w) = old

instance (n old last : Nat) (next : Fin (last+1) → Nat) (w : Nat) :
    Decidable (FilterOK n old last next w) := by
  unfold FilterOK
  split <;> infer_instance

theorem checked_filter {n old last : Nat} {next : Fin (last+1) → Nat} {w : Nat}
    (ok : FilterOK n old last next w) :
    HasFour (bits (n := n+1) old) ∨ ∃ j, next j = old := by
  unfold FilterOK at ok
  split at ok
  · exact Or.inl ⟨_,_,_,_,ok⟩
  · exact Or.inr ⟨rowTarget last w,ok⟩

end W868.NineCatalogue

#print axioms W868.NineCatalogue.checked_filter


namespace W868.NineCatalogue

open W868.SevenFamily

def rawVertex (w pos : Nat) : Nat := (w >>> (4*pos+2)) % 16

def rawAdjacent (E i j : Nat) : Bool := i != j && E.testBit (pairIndex i j)

def TerminalValid (allowThree : Bool) (n old w : Nat) : Prop :=
  if w % 4 = 0 then
    let a := rawVertex w 0
    let b := rawVertex w 1
    let c := rawVertex w 2
    a < n ∧ b < n ∧ c < n ∧ rawAdjacent old a b = true ∧
      rawAdjacent old a c = true ∧ rawAdjacent old b c = true
  else
    allowThree = true ∧ ∀ i j : Fin n, bits old i j = true →
      rowColour n w i.castSucc ≠ rowColour n w j.castSucc

def TerminalFits (n m w : Nat) : Prop :=
  if w % 4 = 0 then
    m.testBit (rawVertex w 0) = true ∧ m.testBit (rawVertex w 1) = true ∧
      m.testBit (rawVertex w 2) = true
  else
    ∀ i : Fin n, m.testBit i.val = true → rowColour n w i.castSucc ≠ rowColour n w (Fin.last n)

instance (allowThree : Bool) (n old w : Nat) : Decidable (TerminalValid allowThree n old w) := by
  unfold TerminalValid
  split <;> infer_instance

instance (n m w : Nat) : Decidable (TerminalFits n m w) := by
  unfold TerminalFits
  split <;> infer_instance

theorem terminal_result {allowThree : Bool} {n old m w : Nat}
    (valid : TerminalValid allowThree n old w) (fits : TerminalFits n m w) :
    HasFour (extension n old m) ∨ (allowThree = true ∧ ThreeColourable (extension n old m)) := by
  unfold TerminalValid at valid
  unfold TerminalFits at fits
  by_cases tag : w % 4 = 0
  · simp [tag] at valid fits
    obtain ⟨ha,hb,hc,ab,ac,bc⟩ := valid
    let a : Fin n := ⟨rawVertex w 0,ha⟩
    let b : Fin n := ⟨rawVertex w 1,hb⟩
    let c : Fin n := ⟨rawVertex w 2,hc⟩
    refine Or.inl ⟨a.castSucc,b.castSucc,c.castSucc,Fin.last n,?_,?_,?_,?_,?_,?_⟩
    · simpa [extension,a,b,bits,rawAdjacent,Nat.ne_of_lt ha,Nat.ne_of_lt hb] using ab
    · simpa [extension,a,c,bits,rawAdjacent,Nat.ne_of_lt ha,Nat.ne_of_lt hc] using ac
    · simpa [extension,a,Nat.ne_of_lt ha] using fits.1
    · simpa [extension,b,c,bits,rawAdjacent,Nat.ne_of_lt hb,Nat.ne_of_lt hc] using bc
    · simpa [extension,b,Nat.ne_of_lt hb] using fits.2.1
    · simpa [extension,c,Nat.ne_of_lt hc] using fits.2.2
  · simp [tag] at valid fits
    refine Or.inr ⟨valid.1,rowColour n w,?_⟩
    intro x y edge
    induction x using Fin.lastCases with
    | last =>
      induction y using Fin.lastCases with
      | last => simp [extension] at edge
      | cast j =>
        have touch : m.testBit j.val = true := by
          simpa [extension,Nat.ne_of_lt j.isLt] using edge
        exact Ne.symm (fits j touch)
    | cast i =>
      induction y using Fin.lastCases with
      | last =>
        apply fits i
        simpa [extension,Nat.ne_of_lt i.isLt] using edge
      | cast j =>
        apply valid.2 i j
        have comparison : (i.castSucc != j.castSucc) = (i != j) :=
          Bool.eq_iff_iff.mpr
            (bne_iff_ne.trans ((not_congr Fin.castSucc_inj).trans bne_iff_ne.symm))
        simpa [extension,Nat.ne_of_lt i.isLt,Nat.ne_of_lt j.isLt,bits,comparison] using edge

def FastRowOK (n old m last terminalLast : Nat) (next : Fin (last+1) → Nat)
    (terminals : Fin (terminalLast+1) → Nat) (w : Nat) : Prop :=
  if w % 4 = 0 then TerminalFits n m (terminals (rowTarget terminalLast w))
  else PermutationOK n old m (next (rowTarget last w)) (rowPermutation w) (rowInverse w)

instance (n old m last terminalLast : Nat) (next : Fin (last+1) → Nat)
    (terminals : Fin (terminalLast+1) → Nat) (w : Nat) :
    Decidable (FastRowOK n old m last terminalLast next terminals w) := by
  unfold FastRowOK
  split <;> infer_instance

theorem checked_fast_row {allowThree : Bool} {n old m last terminalLast : Nat}
    {next : Fin (last+1) → Nat} {terminals : Fin (terminalLast+1) → Nat} {w : Nat}
    (valid : ∀ t, TerminalValid allowThree n old (terminals t))
    (ok : FastRowOK n old m last terminalLast next terminals w) :
    HasFour (extension n old m) ∨ (allowThree = true ∧ ThreeColourable (extension n old m)) ∨
      ∃ j, Represents (bits (next j)) (extension n old m) := by
  unfold FastRowOK at ok
  split at ok
  · rcases terminal_result (valid _) ok with four | three
    · exact Or.inl four
    · exact Or.inr (Or.inl three)
  · exact Or.inr (Or.inr ⟨rowTarget last w,checked_permutation ok⟩)

end W868.NineCatalogue

#print axioms W868.NineCatalogue.terminal_result
#print axioms W868.NineCatalogue.checked_fast_row


namespace W868.NineCatalogue

open W868.SevenFamily

def every : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n+1, f => every n f && f n

theorem every_sound {n : Nat} {f : Nat → Bool} (checked : every n f = true)
    (i : Nat) (bound : i < n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    have both : every n f = true ∧ f n = true := by
      simpa only [every,Bool.and_eq_true] using checked
    by_cases last : i = n
    · simpa only [last] using both.2
    · exact ih both.1 (by omega)

def rawExtension (n old m i j : Nat) : Bool :=
  if i = n then
    if j = n then false else m.testBit j
  else
    if j = n then m.testBit i else rawAdjacent old i j

def permutationValue (n w i : Nat) : Nat := ((w >>> (4*i)) % 16) % (n+1)

def colourValue (w i : Nat) : Nat := ((w >>> (2*i+2)) % 4) % 3

theorem bits_eq_raw {n : Nat} (E : Nat) (i j : Fin n) :
    bits E i j = rawAdjacent E i.val j.val := by
  have comparison : (i != j) = (i.val != j.val) :=
    Bool.eq_iff_iff.mpr
      (bne_iff_ne.trans ((not_congr Fin.ext_iff).trans bne_iff_ne.symm))
  unfold bits rawAdjacent
  rw [comparison]

theorem extension_eq_raw (n old m : Nat) (i j : Fin (n+1)) :
    extension n old m i j = rawExtension n old m i.val j.val := by
  unfold extension rawExtension
  rw [bits_eq_raw]

def permutationCheck (n old m new p inv : Nat) : Bool :=
  every (n+1) (fun i => permutationValue n p (permutationValue n inv i) == i) &&
  every (n+1) (fun i => every (n+1) (fun j =>
    rawExtension n old m (permutationValue n p i) (permutationValue n p j) ==
      rawAdjacent new i j))

theorem permutationCheck_sound {n old m new p inv : Nat}
    (checked : permutationCheck n old m new p inv = true) :
    PermutationOK n old m new p inv := by
  simp only [permutationCheck,Bool.and_eq_true] at checked
  obtain ⟨inverse,edges⟩ := checked
  constructor
  · intro x
    apply Fin.ext
    exact beq_iff_eq.mp (every_sound inverse x.val x.isLt)
  · intro i j
    rw [extension_eq_raw,bits_eq_raw]
    exact beq_iff_eq.mp (every_sound (every_sound edges i.val i.isLt) j.val j.isLt)

def terminalCheck (allowThree : Bool) (n old w : Nat) : Bool :=
  if w % 4 = 0 then
    let a := rawVertex w 0
    let b := rawVertex w 1
    let c := rawVertex w 2
    decide (a < n) && decide (b < n) && decide (c < n) &&
      rawAdjacent old a b && rawAdjacent old a c && rawAdjacent old b c
  else
    allowThree && every n (fun i => every n (fun j =>
      !(rawAdjacent old i j) || (colourValue w i != colourValue w j)))

theorem terminalCheck_sound {allowThree : Bool} {n old w : Nat}
    (checked : terminalCheck allowThree n old w = true) :
    TerminalValid allowThree n old w := by
  unfold terminalCheck at checked
  unfold TerminalValid
  split at checked
  next tag =>
    simp only [tag,ite_true]
    simpa only [Bool.and_eq_true,decide_eq_true_eq,and_assoc] using checked
  next tag =>
    simp only [tag,ite_false]
    simp only [Bool.and_eq_true] at checked
    obtain ⟨allowed,edges⟩ := checked
    refine ⟨allowed,?_⟩
    intro i j adjacent same
    have h := every_sound (every_sound edges i.val i.isLt) j.val j.isLt
    have colours : colourValue w i.val = colourValue w j.val := congrArg Fin.val same
    have edge : rawAdjacent old i.val j.val = true :=
      (bits_eq_raw old i j).symm.trans adjacent
    simp [edge,colours] at h

def terminalFitsCheck (n m w : Nat) : Bool :=
  if w % 4 = 0 then
    m.testBit (rawVertex w 0) && m.testBit (rawVertex w 1) && m.testBit (rawVertex w 2)
  else
    every n (fun i => !(m.testBit i) || (colourValue w i != colourValue w n))

theorem terminalFitsCheck_sound {n m w : Nat}
    (checked : terminalFitsCheck n m w = true) : TerminalFits n m w := by
  unfold terminalFitsCheck at checked
  unfold TerminalFits
  split at checked
  next tag =>
    simp only [tag,ite_true]
    simpa only [Bool.and_eq_true,and_assoc] using checked
  next tag =>
    simp only [tag,ite_false]
    intro i adjacent same
    have h := every_sound checked i.val i.isLt
    have colours : colourValue w i.val = colourValue w n := congrArg Fin.val same
    simp [adjacent,colours] at h

def fastRowCheck (n old m last terminalLast : Nat) (next : Fin (last+1) → Nat)
    (terminals : Fin (terminalLast+1) → Nat) (w : Nat) : Bool :=
  if w % 4 = 0 then terminalFitsCheck n m (terminals (rowTarget terminalLast w))
  else permutationCheck n old m (next (rowTarget last w)) (rowPermutation w) (rowInverse w)

theorem fastRowCheck_sound {n old m last terminalLast : Nat}
    {next : Fin (last+1) → Nat} {terminals : Fin (terminalLast+1) → Nat} {w : Nat}
    (checked : fastRowCheck n old m last terminalLast next terminals w = true) :
    FastRowOK n old m last terminalLast next terminals w := by
  unfold fastRowCheck at checked
  unfold FastRowOK
  split at checked
  next tag =>
    simp only [tag,ite_true]
    exact terminalFitsCheck_sound checked
  next tag =>
    simp only [tag,ite_false]
    exact permutationCheck_sound checked

end W868.NineCatalogue

#print axioms W868.NineCatalogue.every_sound
#print axioms W868.NineCatalogue.permutationCheck_sound
#print axioms W868.NineCatalogue.terminalCheck_sound
#print axioms W868.NineCatalogue.terminalFitsCheck_sound
#print axioms W868.NineCatalogue.fastRowCheck_sound

namespace W868.NineCatalogue

open W868.SevenFamily

def filterCheck (n old last : Nat) (next : Fin (last+1) → Nat) (w : Nat) : Bool :=
  if w % 4 = 0 then
    let a := rowVertex n w 0
    let b := rowVertex n w 1
    let c := rowVertex n w 2
    let d := rowVertex n w 3
    rawAdjacent old a.val b.val && rawAdjacent old a.val c.val &&
      rawAdjacent old a.val d.val && rawAdjacent old b.val c.val &&
      rawAdjacent old b.val d.val && rawAdjacent old c.val d.val
  else next (rowTarget last w) == old

theorem filterCheck_sound {n old last : Nat} {next : Fin (last+1) → Nat} {w : Nat}
    (checked : filterCheck n old last next w = true) : FilterOK n old last next w := by
  unfold filterCheck at checked
  unfold FilterOK
  split at checked
  next tag =>
    simp only [tag,ite_true]
    simpa only [Bool.and_eq_true,bits_eq_raw,and_assoc] using checked
  next tag =>
    simp only [tag,ite_false]
    exact beq_iff_eq.mp checked

end W868.NineCatalogue

#print axioms W868.NineCatalogue.filterCheck_sound

namespace W868.SevenFamily

def table0 (_ : Fin 1) : Nat := 0

def numbers1 : Array Nat := #[0]

def table1 (k : Fin 1) : Nat :=
  (numbers1[k.val / 16]?.getD 0 >>> (0 * (k.val % 16))) % 1

def numbers2 : Array Nat := #[2]

def table2 (k : Fin 2) : Nat :=
  (numbers2[k.val / 16]?.getD 0 >>> (1 * (k.val % 16))) % 2

def numbers3 : Array Nat := #[4000]

def table3 (k : Fin 4) : Nat :=
  (numbers3[k.val / 16]?.getD 0 >>> (3 * (k.val % 16))) % 8

def numbers4 : Array Nat := #[73768085912725611264]

def table4 (k : Fin 11) : Nat :=
  (numbers4[k.val / 16]?.getD 0 >>> (6 * (k.val % 16))) % 64

def numbers5 : Array Nat := #[1280043066374508732510020337790516788734428610560,1457210122684373414206659023965758685089009402760,1048574]

def table5 (k : Fin 34) : Nat :=
  (numbers5[k.val / 16]?.getD 0 >>> (10 * (k.val % 16))) % 1024

def numbers6 : Array Nat := #[821331215056434681078616119867143677706004406170285566900397138164842496,1312663810032907743669259511952205658192849384498570953204588288315243400,1533959095765699680150748382409387785812230468806799322634513176470904832,1580655918585923813861020291757972816098593129929552966117440758461132577,1649567699593489073096163284058829350705714786339415113768787074676224768,1687528380693660603084127668988108092544588195749111206795232605907613569,1705214732661521560193809244464994648115489354403364187233147410527058500,1739293145238011782887950755450242049101046301783548933709116902820150154,1762749026177159246245854510055274374655606164158310478162863557288427168,1532495539438510487918447303646543406516185833903521716]

def table6 (k : Fin 156) : Nat :=
  (numbers6[k.val / 16]?.getD 0 >>> (15 * (k.val % 16))) % 32768

def numbers7 : Array Nat := #[34158720842717318039688794334110011717094524486652545309908966955473588064635506469730335245090160640,58793271447228658507002549854645102769226611325178899870135701502018795368123221355220119518112636652,65486189764515384324723855963624344444298386354632450255819040055315548422518855982994156808674604196,67668101548502530408498504841199453951905845838350044769477661954272408074938322438982758043646621920,69859625306457422377224636440579319350654137912661658232089044562620843539149252368215126748580247616,69977104650852082294779246079859508326424467701488598840212200302937047115282075473159393432260573344,92714696638495405356822419577288467528206442562192326216189590432792150937894629188749482024527462177,99973318895212008641859984304295634453670134059979576617476950890493167258348606731111484069988618472,104727494184903608517002072484907600374796283862141160789213927263893722446382004858220880358503032256,107484253224666908091388287988781723750138874384193683900552075772904835694840283035831824240776573632,113463685338955433219785449199322052288170972697744610470577723623419364555561632598594281949216948276,115379666736270256515668901747784700643323101356956408045978283395507894624118032442095583071101906956,119657516426152896821163875846972439805217615883097302669787402120635227203747589362822881419776909345,119856964696245421133286824980941788778173351315495070982524537547496878768799075795714466719165276168,122130657231492490897802413959500810040227065106221911906051294093739777480046484818525479384972486181,122715717707077952901230720762501762376577628901399425565618813670884298073931717314145338725001588512,123581927615294307394713688748291172071352043152674867434608921140757073992200000439449506908877885440,124127005066936558072661590444009526979968533801224165682237857178468070460887818900225326143248285732,124160980626831995122738438325778074354960378305776470935325548409185225457832114747037751198500020384,126502223783282174825197767679340433193360414204036052745369670907429430115961601680779115592479957510,128332298290369832551778760390997956615618177424192603114123181216889513667287627041886142607231098656,128657101949803708868766917990433903293197761829999047344465700508151625709265395057583397732450391585,128790200737815752208800906039977972788169465106227625397321432905591434232249402515939772866938890594,130707850763410897444552311745579336415403168219795195366457469953921942419537478455900582220562002312,131013030056688920672960665878990144661068144506653822754192132907771030627147702144886787146438797602,131309064615906338064893235941685024572227759740885192958631885017771989201819884044692679017006756612,131760559122583006838494553640993596920242223234095639464305706856153227639262294477721636255347639424,132204844631699816541007099558252044276285654120745097902645429415484105222933377427249694063839813324,132405627515151014862191950216016050440211274693408105026919973442149458199418696306967477539630365376,132570365597191681615249093764936873296326754533312305302974697321459718079352006748317947090790401164,132715345786418583349158211281563371538908633910254534919564136454820199300022537876676144322597244453,132875811888976513515383602409089704975680664757019639888756939785869223793202893238997632874922792609,132910121197164603524176501773799968525472629318422156328267621738051224301657174490619906181979594757,133034942999000418216762652275128861811086768143584627139416793282291476272672290944404247145124618759,133161767288459609242693625609105501631959510216019272333225809366046951426813656259539588210101217704,133183460918506143404462757497252196472329669674015482921789360599070932098111500323882184721225904321,133200281824434851989567721218039337176625348794699442935903333149714196587354507063658946572431815248,134824900842081276258300508364309714685322933719412397237118799453221781564989755762986189573660242700,135233942698594954579891810157918607273726638304885654165714222454376805226000163766992060615206294037,135467566385588027871930037802435530712534636325212490617713787889755493095136493314781242534492303504,135512822641339848131802885774701276413834401365632190304877826731481556382202027790135865525432940465,136417280083205103227657044974558221652894617701815920352127094746816837833157649422763477553270159959,136699497504770671303701465766767915934653028206775668782592420348452067416537736591175991268915228864,137148054966283961575263932625079351907406963284160669008506497020132670717751751492566366675498123232,137284357734117824564110762518169472870239070284539173424716523865695598852422762240498628742862559914,137337690685883940033270216745864529362894326266674998084303013131266886049657830752757278019275416067,137438215623632330169650325237773148496159598943305907499276784600185278084636417693896011633422984584,137508703229492493405434883880657570669447664170102923562130667669987594012718571165131153114228812548,137546416764822901905455437802839010513629891994544586058469669091908894841555276923118262266611330852,137574718606703367208362379584026067488118844502178939520168270903612989957651898829589014740987769177,137634526271941211682805566787074542079824443482882047107908921435551724445778639693085364940252869377,137670838069980685683913406099453576217600259442679149449721353893672207574252333725745376862886917762,137705013879042688131493977170414674448671865766955671940236732414393808803965685893399639954777143528,137715760571519710728584819300369266315422215789334767611062942306105429798616584749662669597455645347,137722168535683029032107176992320730806338908624034997718472979023368532560587203509925572854186736456,138308964476799974867469744891278842905093806713921050447244941776054741146364165805768703441742298024,139146805696177008549256019924995440511686832925439484669304634300072276261610779224856170155162443500,139550507544519278514629560708243595512567675998230773143758480411709494939914740943948686135174090508,139719250615461201875124473785373351450925314276718379952116397190757961004622497450938087303339305248,139763372120206665561066836979991343894351721093605132709462478777652798453752749650279343985151439072,139851681874327184198233145368391984664472031310120108890140841656588761154952062119034846191229596448,139899207610352697948554523820423469965841718474965638068010384817429881890223615038759062439603468448,139910555047051050596088240089868346496774550797817521156965450960480604275375462070582510079677823753,139974501188603282724322760963448653803363033657118962451849703753217756832601142979332105927517010867,139983312140091734751680786033303669477463414770011647252802837419137283496526897236217197318700531569,19342813113829668742496248]

def table7 (k : Fin 1044) : Nat :=
  (numbers7[k.val / 16]?.getD 0 >>> (21 * (k.val % 16))) % 2097152

end W868.SevenFamily
