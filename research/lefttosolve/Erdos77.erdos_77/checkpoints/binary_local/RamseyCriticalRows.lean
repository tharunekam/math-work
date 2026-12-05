prelude
import Init.Omega
import Init.Data.Bool

namespace Erdos77ExtensionRows

/-- Each unordered pair of finite vertices is stored once, with the larger
index first. Entries outside the lower triangle are never queried. -/
abbrev Table := Nat → Nat → Bool
abbrev Mask := Nat → Bool

def size : Nat → Mask → Nat
  | 0,_ => 0
  | n+1,s => size n s+(if s n then 1 else 0)

def Monochrome (n : Nat) (g : Table) (c : Bool) (s : Mask) : Prop :=
  ∀i, i<n → ∀j, j<i → s i=true → s j=true → g i j=c

def Has (n : Nat) (g : Table) (c : Bool) (k : Nat) : Prop :=
  ∃s : Mask, size n s=k ∧ Monochrome n g c s

def Avoid (n : Nat) (g : Table) (k l : Nat) : Prop := ¬Has n g true k ∧ ¬Has n g false l

def extend (g : Table) (n : Nat) (a : Mask) : Table :=
  fun i j => if i=n then a j else g i j

def joinRows (g : Table) (n : Nat) (a b : Mask) (link : Bool) : Table :=
  extend (extend g n a) (n+1) (fun j => if j=n then link else b j)

theorem size_congr {n : Nat} {s t : Mask} (eq : ∀i,i<n → s i=t i) : size n s=size n t := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [size,ih (fun i hi => eq i (by omega)),eq n (by omega)]

/-- Every forbidden clique in a pair of individually valid attachments uses
both new vertices, has their joining color, and leaves a clique of order
two smaller in the old vertices bearing that color in both attachment rows. -/
theorem joined_witness (n k : Nat) (g : Table) (a b : Mask) (link c : Bool)
    (ha : ¬Has (n+1) (extend g n a) c (k+2)) (hb : ¬Has (n+1) (extend g n b) c (k+2))
    (bad : Has (n+2) (joinRows g n a b link) c (k+2)) :
    link=c ∧ ∃s : Mask, size n s=k ∧ Monochrome n g c s ∧
      ∀i, i<n → s i=true → a i=c ∧ b i=c := by
  obtain ⟨s,sz,mono⟩:=bad
  have top : s (n+1)=true := by
    cases h : s (n+1) with
    | true => rfl
    | false =>
      apply False.elim
      apply ha
      refine ⟨s,?_,?_⟩
      · simpa [size,h] using sz
      · intro i hi j hj si sj
        simpa [joinRows,extend,Nat.ne_of_lt hi] using mono i (by omega) j hj si sj
  have mid : s n=true := by
    cases h : s n with
    | true => rfl
    | false =>
      apply False.elim
      apply hb
      let t (i : Nat):=if i=n then true else s i
      have eq : size n t=size n s := size_congr (fun i hi => by simp [t,Nat.ne_of_lt hi])
      refine ⟨t,?_,?_⟩
      · simp [size,h,top] at sz
        have tn : t n=true := if_pos rfl
        rw [size,eq,tn]
        simpa using sz
      · intro i hi j hj ti tj
        have jl : j<n := by omega
        have sj : s j=true := by simpa [t,Nat.ne_of_lt jl] using tj
        by_cases pivot : i=n
        · subst i
          simpa [extend,joinRows,Nat.ne_of_lt jl] using mono (n+1) (by omega) j (by omega) top sj
        · have si : s i=true := by simpa [t,pivot] using ti
          simpa [joinRows,extend,pivot,Nat.ne_of_lt hi] using mono i (by omega) j hj si sj
  have edge:=mono (n+1) (by omega) n (by omega) top mid
  refine ⟨by simpa [joinRows,extend] using edge,s,?_,?_,?_⟩
  · simp [size,mid,top] at sz
    omega
  · intro i hi j hj si sj
    simpa [joinRows,extend,Nat.ne_of_lt hi,show i≠n+1 by omega] using mono i (by omega) j hj si sj
  · intro i hi si
    constructor
    · simpa [joinRows,extend,show n≠n+1 by omega] using mono n (by omega) i hi mid si
    · simpa [joinRows,extend,Nat.ne_of_lt hi] using mono (n+1) (by omega) i (by omega) top si

/-- The Ramsey property on n+2 vertices forces both colors, simultaneously,
for every pair of admissible one-vertex neighborhoods on n old vertices. -/
theorem critical_pair (n r b : Nat) (g : Table) (a z : Mask)
    (threshold : ∀G : Table, Has (n+2) G true (r+2) ∨ Has (n+2) G false (b+2))
    (ha : Avoid (n+1) (extend g n a) (r+2) (b+2)) (hz : Avoid (n+1) (extend g n z) (r+2) (b+2)) :
    (∃s : Mask, size n s=r ∧ Monochrome n g true s ∧ ∀i, i<n → s i=true → a i=true ∧ z i=true) ∧
    (∃s : Mask, size n s=b ∧ Monochrome n g false s ∧ ∀i, i<n → s i=true → a i=false ∧ z i=false) := by
  constructor
  · rcases threshold (joinRows g n a z true) with red|blue
    · exact (joined_witness n r g a z true true ha.1 hz.1 red).2
    · exact (Bool.noConfusion (joined_witness n b g a z true false ha.2 hz.2 blue).1)
  · rcases threshold (joinRows g n a z false) with red|blue
    · exact (Bool.noConfusion (joined_witness n r g a z false true ha.1 hz.1 red).1)
    · exact (joined_witness n b g a z false false ha.2 hz.2 blue).2

private theorem one_coord : ∀x y u v : Bool, (u=true → x=true ∧ y=true) → (v=true → x=false ∧ y=false) →
    (if (x ^^ y) then 1 else 0)+(if u then 1 else 0)+(if v then 1 else 0)≤1 := by decide

private theorem count_disagreements (n : Nat) (a z r b : Mask)
    (red : ∀i,i<n → r i=true → a i=true ∧ z i=true)
    (blue : ∀i,i<n → b i=true → a i=false ∧ z i=false) :
    size n (fun i => a i ^^ z i)+size n r+size n b≤n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have prev:=ih (fun i hi => red i (by omega)) (fun i hi => blue i (by omega))
    have rp:=red n (by omega)
    have bp:=blue n (by omega)
    have h:=one_coord (a n) (z n) (r n) (b n) rp bp
    simp only [size]
    omega

/-- The Hamming distance of two feasible stars plus the two residual clique
orders cannot exceed the old graph order. The threshold assumption is exactly
the all-two-colorings Ramsey property at the two-new-vertex order. -/
theorem critical_distance (n r b : Nat) (g : Table) (a z : Mask)
    (threshold : ∀G : Table, Has (n+2) G true (r+2) ∨ Has (n+2) G false (b+2))
    (ha : Avoid (n+1) (extend g n a) (r+2) (b+2)) (hz : Avoid (n+1) (extend g n z) (r+2) (b+2)) :
    size n (fun i => a i ^^ z i)+r+b≤n := by
  obtain ⟨⟨s,rs,_,sr⟩,⟨t,bt,_,tb⟩⟩:=critical_pair n r b g a z threshold ha hz
  simpa only [rs,bt] using count_disagreements n a z s t sr tb

end Erdos77ExtensionRows

#print axioms Erdos77ExtensionRows.joined_witness
#print axioms Erdos77ExtensionRows.critical_pair
#print axioms Erdos77ExtensionRows.critical_distance
