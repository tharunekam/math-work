import Init

namespace SquareAdditiveSearch

/-- False gives a difference divisible by m and true gives a sum. -/
def SignedMod (m x y : Int) : Bool → Prop
  | false => m ∣ x-y
  | true => m ∣ x+y

structure ThreeSigns where
  a : Bool
  b : Bool
  c : Bool
  deriving DecidableEq

def ThreeSigns.flip (s : ThreeSigns) : ThreeSigns := ⟨!s.a,!s.b,!s.c⟩
def ThreeSigns.relative (s t : ThreeSigns) : ThreeSigns :=
  ⟨s.a.xor t.a, s.b.xor t.b, s.c.xor t.c⟩

def ThreeSigns.key (s : ThreeSigns) : Fin 4 :=
  match s.a.xor s.b, s.a.xor s.c with
  | false, false => 0
  | false, true => 1
  | true, false => 2
  | true, true => 3

private theorem sameKey (s t : ThreeSigns) :
    s.key=t.key → t=s ∨ t=s.flip := by
  obtain ⟨a,b,c⟩ := s
  obtain ⟨d,e,f⟩ := t
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

private theorem flipRelative (s t : ThreeSigns) :
    s.flip.relative t = (s.relative t).flip := by
  obtain ⟨a,b,c⟩ := s
  obtain ⟨d,e,f⟩ := t
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl

private theorem keyCollision (f : Fin 5 → Fin 4) :
    ∃ i j : Fin 5, i<j ∧ f i=f j := by
  have four : ∀ a b c d e : Fin 4, a=b ∨ a=c ∨ a=d ∨ a=e ∨
    b=c ∨ b=d ∨ b=e ∨ c=d ∨ c=e ∨ d=e := by decide
  rcases four (f 0) (f 1) (f 2) (f 3) (f 4) with h|h|h|h|h|h|h|h|h|h
  · exact ⟨0,1,by decide,h⟩
  · exact ⟨0,2,by decide,h⟩
  · exact ⟨0,3,by decide,h⟩
  · exact ⟨0,4,by decide,h⟩
  · exact ⟨1,2,by decide,h⟩
  · exact ⟨1,3,by decide,h⟩
  · exact ⟨1,4,by decide,h⟩
  · exact ⟨2,3,by decide,h⟩
  · exact ⟨2,4,by decide,h⟩
  · exact ⟨3,4,by decide,h⟩

/-- Transport any two signed residues to a new common base. Integer
    subtraction keeps the orientation valid on both sides of that base. -/
theorem signedMod_relative {m x y z : Int} {a b : Bool}
    (hx : SignedMod m x z a) (hy : SignedMod m y z b) :
    SignedMod m x y (a.xor b) := by
  cases a <;> cases b <;> obtain ⟨v,hv⟩ := hx <;> obtain ⟨w,hw⟩ := hy
  · refine ⟨v-w,?_⟩
    rw [Int.mul_sub]
    omega
  · refine ⟨v+w,?_⟩
    rw [Int.mul_add]
    omega
  · refine ⟨v+w,?_⟩
    rw [Int.mul_add]
    omega
  · refine ⟨v-w,?_⟩
    rw [Int.mul_sub]
    omega

def TripleResidue (A B C x y : Int) (s : ThreeSigns) : Prop :=
  SignedMod A x y s.a ∧ SignedMod B x y s.b ∧ SignedMod C x y s.c

private theorem tripleRelative {A B C x y z : Int} {s t : ThreeSigns}
    (h : TripleResidue A B C x z s) (g : TripleResidue A B C y z t) :
    TripleResidue A B C x y (s.relative t) :=
  ⟨signedMod_relative h.1 g.1, signedMod_relative h.2.1 g.2.1,
    signedMod_relative h.2.2 g.2.2⟩

private theorem chooseSign {m x y : Int} (h : m∣x-y ∨ m∣x+y) :
    ∃ b : Bool, SignedMod m x y b := by
  rcases h with hd|hs
  · exact ⟨false,hd⟩
  · exact ⟨true,hs⟩

/-- Five cleared roots have only four three-block sign patterns up to
    simultaneous reversal. One colliding pair works relative to EVERY
    third base. This includes a base numerically between the pair and lets
    a search cover a missing column without assuming it keeps the minimum. -/
theorem five_roots_same_partition {A B C z : Int} (x : Fin 5 → Int)
    (a : ∀ i, A∣x i-z ∨ A∣x i+z)
    (b : ∀ i, B∣x i-z ∨ B∣x i+z)
    (c : ∀ i, C∣x i-z ∨ C∣x i+z) :
    ∃ i j : Fin 5, i<j ∧ ∀ k : Fin 5, ∃ t : ThreeSigns,
      TripleResidue A B C (x i) (x k) t ∧
      (TripleResidue A B C (x j) (x k) t ∨
        TripleResidue A B C (x j) (x k) t.flip) := by
  let s (i : Fin 5) : ThreeSigns := ⟨Classical.choose (chooseSign (a i)),
    Classical.choose (chooseSign (b i)),Classical.choose (chooseSign (c i))⟩
  have h (i) : TripleResidue A B C (x i) z (s i) :=
    ⟨Classical.choose_spec (chooseSign (a i)),Classical.choose_spec (chooseSign (b i)),
      Classical.choose_spec (chooseSign (c i))⟩
  obtain ⟨i,j,ij,key⟩ := keyCollision (fun i => (s i).key)
  refine ⟨i,j,ij,?_⟩
  intro k
  refine ⟨(s i).relative (s k),tripleRelative (h i) (h k),?_⟩
  have jk := tripleRelative (h j) (h k)
  rcases sameKey _ _ key with e|e
  · exact Or.inl (e ▸ jk)
  · rw [e,flipRelative] at jk
    exact Or.inr jk

end SquareAdditiveSearch

#print axioms SquareAdditiveSearch.five_roots_same_partition
