import Std

namespace FleetHelpers.WeakBipartiteSix

def bit (m : Fin 8) (i : Fin 3) : Bool := m.val.testBit i.val
def encode (a b c : Bool) : Fin 8 :=
  ⟨a.toNat+2*b.toNat+4*c.toNat, by cases a <;> cases b <;> cases c <;> decide⟩
def maskOf (f : Fin 3 → Bool) := encode (f 0) (f 1) (f 2)
def three (f : Fin 3 → Nat) := f 0+f 1+f 2
def size (m : Fin 8) := three fun i=>(bit m i).toNat
def other (q : Fin 3) : Fin 3 × Fin 3 :=
  if q=0 then (1,2) else if q=1 then (2,0) else (0,1)

theorem bit_encode : ∀ a b c : Bool,
    bit (encode a b c) 0=a ∧ bit (encode a b c) 1=b ∧ bit (encode a b c) 2=c := by decide
theorem bit_maskOf (f : Fin 3→Bool) (i : Fin 3) : bit (maskOf f) i=f i := by
  have h := bit_encode (f 0) (f 1) (f 2)
  have eq : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases eq with eq|eq|eq
  · subst i; exact h.1
  · subst i; exact h.2.1
  · subst i; exact h.2.2
theorem covers : ∀ q i : Fin 3,i≠q ↔ i=(other q).1 ∨ i=(other q).2 := by decide

/-- The bits in a column record the three A pairs, indexed by the A vertex
omitted from each pair. For two B vertices, a set of allowed singleton
A vertices must be independent in the two columns' intersection. -/
def safe (x z y : Fin 8) : Prop :=
  ∀ p : Fin 3, bit x p=true → bit z p=true → ¬(∀ i : Fin 3,i≠p→bit y i=true)
instance (x z y : Fin 8) : Decidable (safe x z y) := by unfold safe; infer_instance
def capacity (x z : Fin 8) : Nat :=
  let common := x.val &&& z.val
  if common=0 then 3 else if common=7 then 1 else 2

set_option maxRecDepth 10000 in
theorem independent_card : ∀ x z y : Fin 8,safe x z y → size y≤capacity x z := by decide +kernel

set_option maxRecDepth 10000 in
theorem column_frontier : ∀ x y z : Fin 8,
    let s := size x+size y+size z
    let t := capacity y z+capacity z x+capacity x y
    s+t≤13 ∧ 2*s+t≤21 := by decide +kernel

def columnSum (X : Fin 3→Fin 3→Bool) := three fun j=>three fun i=>(X i j).toNat
def noTetra (X Y : Fin 3→Fin 3→Bool) : Prop :=
  ∀ p q,¬((∀ j,j≠q→X p j=true) ∧ (∀ i,i≠p→Y i q=true))

/-- The exact two weighted facets used in the sampling bound. X indexes
AAB edges by the missing A vertex and present B vertex; Y indexes ABB
edges by the present A vertex and missing B vertex. -/
theorem six (X Y : Fin 3→Fin 3→Bool) (tetra : noTetra X Y) :
    columnSum X+columnSum Y≤13 ∧ 2*columnSum X+columnSum Y≤21 := by
  let x := fun j=>maskOf fun i=>X i j
  let y := fun j=>maskOf fun i=>Y i j
  have valid (q : Fin 3) : safe (x (other q).1) (x (other q).2) (y q) := by
    intro p h1 h2 h3
    simp only [x,y,bit_maskOf] at h1 h2 h3
    apply tetra p q
    refine ⟨?_,h3⟩
    intro j hj
    rcases (covers q j).mp hj with eq|eq
    · simpa only [eq] using h1
    · simpa only [eq] using h2
  have b0 := independent_card _ _ _ (valid 0)
  have b1 := independent_card _ _ _ (valid 1)
  have b2 := independent_card _ _ _ (valid 2)
  have final := column_frontier (x 0) (x 1) (x 2)
  have name (Z : Fin 3→Fin 3→Bool) :
      columnSum Z=three fun j=>size (maskOf fun i=>Z i j) := by
    simp only [columnSum,three,size,bit_maskOf]
  rw [name X,name Y]
  change three (fun j=>size (x j))+three (fun j=>size (y j))≤13 ∧
    2*three (fun j=>size (x j))+three (fun j=>size (y j))≤21
  have c0 : other 0=(1,2) := rfl
  have c1 : other 1=(2,0) := rfl
  have c2 : other 2=(0,1) := rfl
  rw [c0] at b0
  rw [c1] at b1
  rw [c2] at b2
  dsimp only at b0 b1 b2 final
  change (size (x 0) + size (x 1) + size (x 2)) +
      (size (y 0) + size (y 1) + size (y 2)) ≤ 13 ∧
    2 * (size (x 0) + size (x 1) + size (x 2)) +
      (size (y 0) + size (y 1) + size (y 2)) ≤ 21
  omega

end FleetHelpers.WeakBipartiteSix
