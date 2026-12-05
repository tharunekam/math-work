import RegisteredDistance

open scoped MatrixGroups

namespace MO515077.MatrixCoordinates

open OMA.S_mo_515077 DistanceCertificate

/-- The four entries are executable for every positive modulus. -/
@[ext] structure Entries (R : Type) where
  a : R
  b : R
  c : R
  d : R
  deriving DecidableEq, Fintype

inductive Move where
  | rotate | unrotate | translate | untranslate
  deriving DecidableEq

instance : Fintype Move where
  elems := {.rotate, .unrotate, .translate, .untranslate}
  complete x := by cases x <;> simp

private abbrev G (n : ℕ) := SL(2, ZMod n)

def identity (R : Type) [Zero R] [One R] : Entries R := ⟨1,0,0,1⟩

def det {R : Type} [CommRing R] (x : Entries R) : R := x.a*x.d-x.b*x.c

def move {R : Type} [CommRing R] : Move → Entries R → Entries R
  | .rotate, x => ⟨-x.c,-x.d,x.a,x.b⟩
  | .unrotate, x => ⟨x.c,x.d,-x.a,-x.b⟩
  | .translate, x => ⟨x.a+x.c,x.b+x.d,x.c,x.d⟩
  | .untranslate, x => ⟨x.a-x.c,x.b-x.d,x.c,x.d⟩

def reverse : Move → Move
  | .rotate => .unrotate
  | .unrotate => .rotate
  | .translate => .untranslate
  | .untranslate => .translate

@[simp] theorem move_reverse {R : Type} [CommRing R] (j : Move) (x : Entries R) :
    move (reverse j) (move j x) = x := by
  cases j <;> cases x <;> simp [move,reverse]

def read {n : ℕ} (g : G n) : Entries (ZMod n) := ⟨g 0 0,g 0 1,g 1 0,g 1 1⟩

theorem read_det {n : ℕ} (g : G n) : det (read g) = 1 := by
  simpa only [Matrix.det_fin_two, det, read] using g.property

def build {n : ℕ} (q : Entries (ZMod n)) (h : det q=1) : G n :=
  ⟨!![q.a,q.b;q.c,q.d], by simpa [Matrix.det_fin_two,det] using h⟩

@[simp] theorem read_build {n : ℕ} (q : Entries (ZMod n)) (h : det q=1) :
    read (build q h)=q := by cases q; rfl

theorem read_injective {n : ℕ} : Function.Injective (read (n:=n)) := by
  intro x y eq
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j
  · exact congrArg Entries.a eq
  · exact congrArg Entries.b eq
  · exact congrArg Entries.c eq
  · exact congrArg Entries.d eq

@[simp] theorem read_one (n : ℕ) : read (1 : G n) = identity (ZMod n) := by
  apply Entries.ext <;> simp [read,identity, Matrix.one_apply]

private def prod {R : Type} [CommRing R] (x y : Entries R) : Entries R :=
  ⟨x.a*y.a+x.b*y.c, x.a*y.b+x.b*y.d, x.c*y.a+x.d*y.c, x.c*y.b+x.d*y.d⟩

private theorem read_mul {n : ℕ} (x y : G n) : read (x*y)=prod (read x) (read y) := by
  apply Entries.ext <;>
    simp [read,prod,Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two]

private abbrev S (n : ℕ) : G n :=
  Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod n)) ModularGroup.S

private abbrev T (n : ℕ) : G n :=
  Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod n)) ModularGroup.T

private theorem read_S (n : ℕ) : read (S n)=⟨0,-1,1,0⟩ := by
  change (⟨((0 : ℤ) : ZMod n), ((-1 : ℤ) : ZMod n), ((1 : ℤ) : ZMod n), ((0 : ℤ) : ZMod n)⟩ : Entries (ZMod n)) = _
  simp

private theorem read_T (n : ℕ) : read (T n)=⟨1,1,0,1⟩ := by
  change (⟨((1 : ℤ) : ZMod n), ((1 : ℤ) : ZMod n), ((0 : ℤ) : ZMod n), ((1 : ℤ) : ZMod n)⟩ : Entries (ZMod n)) = _
  simp

private def letter (n : ℕ) : Move → G n
  | .rotate => S n
  | .unrotate => (S n)⁻¹
  | .translate => T n
  | .untranslate => (T n)⁻¹

private theorem reverse_letter (n : ℕ) (j : Move) :
    letter n (reverse j) = (letter n j)⁻¹ := by
  cases j <;> simp [letter,reverse]

private theorem letter_mem (n : ℕ) (j : Move) : letter n j ∈ generators n := by
  cases j <;> simp [generators,letter,S,T]

private theorem mem_letters {n : ℕ} {a : G n} (h : a ∈ generators n) :
    ∃ j : Move, a = letter n j := by
  change a ∈ ({S n,(S n)⁻¹,T n,(T n)⁻¹} : Set (G n)) at h
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  rcases h with h|h|h|h
  · exact ⟨.rotate,h⟩
  · exact ⟨.unrotate,h⟩
  · exact ⟨.translate,h⟩
  · exact ⟨.untranslate,h⟩

private theorem read_rotate {n : ℕ} (x : G n) :
    read (S n*x)=move .rotate (read x) := by
  rw [read_mul,read_S]
  simp [prod,move]

private theorem read_translate {n : ℕ} (x : G n) :
    read (T n*x)=move .translate (read x) := by
  rw [read_mul,read_T]
  simp [prod,move]

private theorem read_step {n : ℕ} (j : Move) (x : G n) :
    read (letter n j*x)=move j (read x) := by
  cases j with
  | rotate => exact read_rotate x
  | translate => exact read_translate x
  | unrotate =>
    calc
      read ((S n)⁻¹*x) = move (reverse .rotate) (move .rotate (read ((S n)⁻¹*x))) :=
        (move_reverse .rotate _).symm
      _ = move (reverse .rotate) (read (S n*((S n)⁻¹*x))) :=
        congrArg (move (reverse .rotate)) (read_rotate ((S n)⁻¹*x)).symm
      _ = move (reverse .rotate) (read x) := by rw [mul_inv_cancel_left]
  | untranslate =>
    calc
      read ((T n)⁻¹*x) = move (reverse .translate) (move .translate (read ((T n)⁻¹*x))) :=
        (move_reverse .translate _).symm
      _ = move (reverse .translate) (read (T n*((T n)⁻¹*x))) :=
        congrArg (move (reverse .translate)) (read_translate ((T n)⁻¹*x)).symm
      _ = move (reverse .translate) (read x) := by rw [mul_inv_cancel_left]

/-- Finite table checks for all four signed moves of the registered group. -/
structure Checks {n : ℕ} (label : Entries (ZMod n) → ℕ) : Prop where
  start : label (identity (ZMod n))=0
  zero : ∀ q, det q=1 → label q=0 → q=identity (ZMod n)
  bound : ∀ q, det q=1 → ∀ j, label (move j q) ≤ label q+1
  previous : ∀ q, det q=1 → 0<label q → ∃ j, label (move j q)+1=label q

theorem certificate {n : ℕ} {label : Entries (ZMod n) → ℕ} (t : Checks label) :
    Certificate 1 (RegisteredDistance.edge n) (fun g => label (read g)) where
  start := by simpa only [read_one] using t.start
  zero := by
    intro x h
    apply read_injective
    rw [read_one]
    exact t.zero _ (read_det _) h
  bound := by
    rintro x y ⟨a,ha,rfl⟩
    obtain ⟨j,rfl⟩ := mem_letters ha
    rw [read_step]
    exact t.bound _ (read_det _) j
  previous := by
    intro y d h
    have pos : 0<label (read y) := by omega
    obtain ⟨j,hj⟩ := t.previous _ (read_det _) pos
    refine ⟨letter n j*y,?_,letter n (reverse j),letter_mem _ _,?_⟩
    · rw [read_step]
      omega
    · rw [reverse_letter,inv_mul_cancel_left]

theorem layerSize_eq_label {n : ℕ} {label : Entries (ZMod n) → ℕ}
    (t : Checks label) (d : ℕ) :
    layerSize n d = Nat.card {q : Entries (ZMod n) // det q=1 ∧ label q=d} := by
  rw [RegisteredDistance.layerSize_eq_card (certificate t)]
  apply Nat.card_congr
  exact
    { toFun := fun x => ⟨read x.val,read_det _,x.property⟩
      invFun := fun q => ⟨build q.val q.property.1, by simpa only [read_build] using q.property.2⟩
      left_inv := fun x => Subtype.ext (read_injective (read_build (read x.val) (read_det x.val)))
      right_inv := fun q => Subtype.ext (read_build q.val q.property.1) }

def count (n : ℕ) [NeZero n] (label : Entries (ZMod n) → ℕ) (d : ℕ) : ℕ :=
  (Finset.univ.filter (fun q => det q=1 ∧ label q=d)).card

theorem layers {n : ℕ} [NeZero n] {label : Entries (ZMod n) → ℕ}
    (t : Checks label) (d : ℕ) : layerSize n d = count n label d := by
  simpa only [count, Nat.card_eq_fintype_card, Fintype.card_subtype] using layerSize_eq_label t d

theorem extinct {n : ℕ} [NeZero n] {label : Entries (ZMod n) → ℕ}
    (t : Checks label) {D d : ℕ} (top : ∀ q, det q=1 → label q ≤ D) (hd : D<d) :
    layerSize n d=0 := by
  rw [layerSize_eq_label t]
  letI : IsEmpty {q : Entries (ZMod n) // det q=1 ∧ label q=d} := ⟨by
    rintro ⟨q,hq,he⟩
    have ht := top q hq
    omega⟩
  exact Nat.card_of_isEmpty

/-- Finite comparisons suffice for the full infinite unimodality statement
once the certificate bounds every label by D. -/
theorem unimodal_of_finite_checks {n : ℕ} [NeZero n] {label : Entries (ZMod n) → ℕ}
    (t : Checks label) (peak D : ℕ)
    (top : ∀ q, det q=1 → label q ≤ D)
    (rise : ∀ i : Fin peak, count n label i ≤ count n label ((i:ℕ)+1))
    (fall : ∀ i : Fin (D+1), peak ≤ (i:ℕ) → count n label ((i:ℕ)+1) ≤ count n label i) :
    ∃ m : ℕ, (∀ d < m, layerSize n d ≤ layerSize n (d+1)) ∧
      (∀ d ≥ m, layerSize n (d+1) ≤ layerSize n d) := by
  refine ⟨peak,?_,?_⟩
  · intro d hd
    simpa only [layers t] using rise ⟨d,hd⟩
  · intro d hd
    by_cases h : d ≤ D
    · simpa only [layers t] using fall ⟨d,by omega⟩ hd
    · have hz := extinct t top (d:=d+1) (by omega : D<d+1)
      rw [hz]
      exact Nat.zero_le _

#print axioms unimodal_of_finite_checks
#print axioms read_det
#print axioms read_injective
#print axioms certificate
#print axioms layerSize_eq_label
#print axioms layers
#print axioms extinct

end MO515077.MatrixCoordinates
