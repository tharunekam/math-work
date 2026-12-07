import Mathlib

set_option autoImplicit false

set_option warningAsError true
set_option maxRecDepth 65536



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

theorem extension_eq_raw (n old m : Nat) (i j : Fin (n+1)) :
    extension n old m i j = rawExtension n old m i.val j.val := rfl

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
    have edge : rawAdjacent old i.val j.val = true := adjacent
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

namespace W868.NineCatalogue.LocalPilot

open W868.SevenFamily

def targets : Array Nat := #[66623651847,67652440577,68318960288]
def table (i : Fin 3) : Nat := targets[i.val]?.getD 0

def terminalWords : Array Nat := #[5388,100673,106817,107585,149905,156049,156817,366657,368961,369729,432145,432193,434449,434497,435217,435265,627265,628801,631873,676369,677905,680977]
def terminal (i : Fin 22) : Nat := terminalWords[i.val]?.getD 0

def routes : Array Nat := #[12,36,36,36,12,72,72,72,36,36,36,36,72,72,72,72,12,72,72,72,12,72,72,72,72,72,72,72,72,72,72,72,12,36,36,36,12,68,68,68,36,36,36,36,68,68,68,68,12,32,32,32,12,64,64,64,0,0,0,0,0,0,0,0,12,36,36,36,12,84,84,84,36,36,36,36,8,84,84,84,12,28,28,28,12,84,84,84,28,28,28,28,4,84,84,84,12,36,36,36,12,56,80,80,36,36,36,36,8,56,80,80,12,32,32,32,12,48,76,76,0,0,0,0,0,0,0,0,12,72,72,72,12,72,72,72,72,72,72,72,72,72,72,72,12,72,72,72,12,72,72,72,72,72,72,72,72,72,72,72,12,60,60,60,12,68,68,68,60,60,60,60,68,68,68,68,12,52,52,52,12,64,64,64,0,0,0,0,0,0,0,0,12,60,60,60,12,56,24,163668078779931725245120514,60,60,60,60,8,56,20,162378705479859960569659398,12,44,44,44,12,40,24,162380642388005292258557958,44,44,44,44,4,40,16,161091545789159311233318922,12,60,60,60,12,56,24,162407205699489026197880838,60,60,60,60,8,56,20,161122536319220735466012682,12,52,52,52,12,48,24,161124196526188468837220362,0,0,0,0,0,0,0,0]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem terminalsChecked : every 22 (fun i =>
    terminalCheck true 8 6480388 (terminalWords[i]?.getD 0)) = true := by rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem rowsChecked : every 256 (fun m =>
    fastRowCheck 8 6480388 m 2 21
      table terminal (routes[m]?.getD 0)) = true := by rfl

theorem terminalValid (i : Fin 22) : TerminalValid true 8 6480388 (terminal i) :=
  terminalCheck_sound (every_sound terminalsChecked i.val i.isLt)

theorem complete (m : Fin 256) : HasFour (extension 8 6480388 m.val) ∨
    ThreeColourable (extension 8 6480388 m.val) ∨
    ∃ i, Represents (bits (table i)) (extension 8 6480388 m.val) := by
  have rows := fastRowCheck_sound (every_sound rowsChecked m.val m.isLt)
  rcases checked_fast_row terminalValid rows with four | three | representative
  · exact Or.inl four
  · exact Or.inr (Or.inl three.2)
  · exact Or.inr (Or.inr representative)

end W868.NineCatalogue.LocalPilot

#print axioms W868.NineCatalogue.LocalPilot.terminalsChecked
#print axioms W868.NineCatalogue.LocalPilot.rowsChecked
#print axioms W868.NineCatalogue.LocalPilot.complete
