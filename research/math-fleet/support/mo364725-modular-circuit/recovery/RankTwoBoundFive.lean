import Mathlib

/-!
# Rank-two bound-five obstruction (recovery research, 2026-12-05)

Ordinary mathematical theorem: a finite family generating Z² with absolute
two-row minors at most five and no unit minor has at most seven distinct
nonzero row classes modulo sign and at most four primitive classes. Both
bounds are sharp separately. No claim about a physical simplicial matrix.

Proof: spanning modulo two supplies a pair with odd determinant, necessarily
3 or 5 in magnitude. At least one row is primitive: both row gcds divide that
prime, and both being divisible by it would make the determinant divisible
by its square. Extend the primitive row to an integral basis by Bezout; after
one unimodular coordinate transformation and sign choices the anchors are
(1,0),(t,p) with p=3 or 5, and a shear plus reflection gives
0 <= t <= floor(p/2). Sign-normalize all nonzero rows so y>0 or y=0,x>0.
The allowed determinants against the anchors are y and t*y-p*x, both
in {0,±2,±3,±4,±5}. The five tables below enumerate all possibilities:
0<=y<=5 and |x|<=5 since |p*x|<=5*t+5. Each table has a seven-color
incompatibility partition: distinct rows of the same color have a forbidden
determinant. The primitive subfamilies have a four-color partition.
Thus every compatible family injects into these colors. This proof is a finite
integer chart certificate, not a census of physical matrices.
Sharp seven-class example: (1,0),(0,3),(-1,2),(0,2),(1,2),(0,4),(0,5).
Sharp four-primitive example: (1,0),(1,3),(3,4),(3,5).
Both have determinants bounded by five and no unit determinant; their minors
include 2 and 3 in the first case, 3 and 4 in the second, hence gcd one.
All assertions were independently checked by exhaustive subset enumeration
of the five finite normalized charts. Candidate Lean below is NOT compiled
or kernel-verified; normalization and the lattice consequence are ordinary
mathematics only. No active lease asserted; this is on the recovery branch.
For a primitive rank-two kernel lattice chart with intrinsic deletion indices
bounded by five, eight nonzero classes or five primitive classes force an
intrinsic index-one retained basis. No ambient saturation assumption is used.
-/

namespace W112.ModularCircuit.RankTwoBoundFive

abbrev Row := ℤ × ℤ
abbrev det2 (a b : Row) : ℤ := a.1*b.2-a.2*b.1
abbrev allowed (z : ℤ) : Prop :=
  z = 0 ∨ z = 2 ∨ z = -2 ∨ z = 3 ∨ z = -3 ∨ z = 4 ∨ z = -4 ∨ z = 5 ∨ z = -5
abbrev normalized (a : Row) : Prop := 0 ≤ a.2 ∧ (a.2 = 0 → 0 < a.1)
abbrev primitive (a : Row) : Prop := Nat.gcd a.1.natAbs a.2.natAbs = 1

def c3_0Rows : Fin 13 → Row := ![(1,0), (0,3), (-1,2), (0,2), (1,2), (-1,3), (1,3), (-1,4), (0,4), (1,4), (-1,5), (0,5), (1,5)]
def c3_0Colors : Fin 13 → Fin 7 := ![0,1,5,2,6,5,6,6,3,5,6,4,5]
def c3_0PrimitiveColors : Fin 13 → Fin 4 := ![0,0,1,0,2,1,2,2,0,1,2,0,1]

theorem c3_0_color : ∀ i j : Fin 13, allowed (det2 (c3_0Rows i) (c3_0Rows j)) →
    c3_0Colors i = c3_0Colors j → c3_0Rows i = c3_0Rows j := by decide

theorem c3_0_primitive_color : ∀ i j : Fin 13, primitive (c3_0Rows i) →
    primitive (c3_0Rows j) → allowed (det2 (c3_0Rows i) (c3_0Rows j)) →
    c3_0PrimitiveColors i = c3_0PrimitiveColors j → c3_0Rows i = c3_0Rows j := by decide

theorem c3_0_cover (a : Row) (hn : normalized a)
    (ha : allowed (det2 (1,0) a)) (hb : allowed (det2 (0,3) a)) :
    ∃ i : Fin 13, c3_0Rows i = a := by
  rcases a with ⟨x,y⟩
  have h : (x = 1 ∧ y = 0) ∨
      (x = 0 ∧ y = 3) ∨
      (x = -1 ∧ y = 2) ∨
      (x = 0 ∧ y = 2) ∨
      (x = 1 ∧ y = 2) ∨
      (x = -1 ∧ y = 3) ∨
      (x = 1 ∧ y = 3) ∨
      (x = -1 ∧ y = 4) ∨
      (x = 0 ∧ y = 4) ∨
      (x = 1 ∧ y = 4) ∨
      (x = -1 ∧ y = 5) ∨
      (x = 0 ∧ y = 5) ∨
      (x = 1 ∧ y = 5) := by
    simp [normalized] at hn
    simp [det2, allowed] at ha hb
    omega
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨3, by decide⟩
  · exact ⟨4, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨6, by decide⟩
  · exact ⟨7, by decide⟩
  · exact ⟨8, by decide⟩
  · exact ⟨9, by decide⟩
  · exact ⟨10, by decide⟩
  · exact ⟨11, by decide⟩
  · exact ⟨12, by decide⟩

def c3_1Rows : Fin 13 → Row := ![(1,0), (1,3), (-1,2), (0,2), (2,2), (0,3), (2,3), (0,4), (2,4), (3,4), (0,5), (1,5), (3,5)]
def c3_1Colors : Fin 13 → Fin 7 := ![0,1,6,2,3,3,5,4,4,2,5,6,5]
def c3_1PrimitiveColors : Fin 13 → Fin 4 := ![0,1,2,0,0,0,2,0,0,2,0,2,3]

theorem c3_1_color : ∀ i j : Fin 13, allowed (det2 (c3_1Rows i) (c3_1Rows j)) →
    c3_1Colors i = c3_1Colors j → c3_1Rows i = c3_1Rows j := by decide

theorem c3_1_primitive_color : ∀ i j : Fin 13, primitive (c3_1Rows i) →
    primitive (c3_1Rows j) → allowed (det2 (c3_1Rows i) (c3_1Rows j)) →
    c3_1PrimitiveColors i = c3_1PrimitiveColors j → c3_1Rows i = c3_1Rows j := by decide

theorem c3_1_cover (a : Row) (hn : normalized a)
    (ha : allowed (det2 (1,0) a)) (hb : allowed (det2 (1,3) a)) :
    ∃ i : Fin 13, c3_1Rows i = a := by
  rcases a with ⟨x,y⟩
  have h : (x = 1 ∧ y = 0) ∨
      (x = 1 ∧ y = 3) ∨
      (x = -1 ∧ y = 2) ∨
      (x = 0 ∧ y = 2) ∨
      (x = 2 ∧ y = 2) ∨
      (x = 0 ∧ y = 3) ∨
      (x = 2 ∧ y = 3) ∨
      (x = 0 ∧ y = 4) ∨
      (x = 2 ∧ y = 4) ∨
      (x = 3 ∧ y = 4) ∨
      (x = 0 ∧ y = 5) ∨
      (x = 1 ∧ y = 5) ∨
      (x = 3 ∧ y = 5) := by
    simp [normalized] at hn
    simp [det2, allowed] at ha hb
    omega
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨3, by decide⟩
  · exact ⟨4, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨6, by decide⟩
  · exact ⟨7, by decide⟩
  · exact ⟨8, by decide⟩
  · exact ⟨9, by decide⟩
  · exact ⟨10, by decide⟩
  · exact ⟨11, by decide⟩
  · exact ⟨12, by decide⟩

def c5_0Rows : Fin 13 → Row := ![(1,0), (0,5), (-1,2), (0,2), (1,2), (-1,3), (0,3), (1,3), (-1,4), (0,4), (1,4), (-1,5), (1,5)]
def c5_0Colors : Fin 13 → Fin 7 := ![0,1,5,2,6,5,3,6,6,4,5,6,5]
def c5_0PrimitiveColors : Fin 13 → Fin 4 := ![0,0,1,0,2,1,0,2,2,0,1,2,1]

theorem c5_0_color : ∀ i j : Fin 13, allowed (det2 (c5_0Rows i) (c5_0Rows j)) →
    c5_0Colors i = c5_0Colors j → c5_0Rows i = c5_0Rows j := by decide

theorem c5_0_primitive_color : ∀ i j : Fin 13, primitive (c5_0Rows i) →
    primitive (c5_0Rows j) → allowed (det2 (c5_0Rows i) (c5_0Rows j)) →
    c5_0PrimitiveColors i = c5_0PrimitiveColors j → c5_0Rows i = c5_0Rows j := by decide

theorem c5_0_cover (a : Row) (hn : normalized a)
    (ha : allowed (det2 (1,0) a)) (hb : allowed (det2 (0,5) a)) :
    ∃ i : Fin 13, c5_0Rows i = a := by
  rcases a with ⟨x,y⟩
  have h : (x = 1 ∧ y = 0) ∨
      (x = 0 ∧ y = 5) ∨
      (x = -1 ∧ y = 2) ∨
      (x = 0 ∧ y = 2) ∨
      (x = 1 ∧ y = 2) ∨
      (x = -1 ∧ y = 3) ∨
      (x = 0 ∧ y = 3) ∨
      (x = 1 ∧ y = 3) ∨
      (x = -1 ∧ y = 4) ∨
      (x = 0 ∧ y = 4) ∨
      (x = 1 ∧ y = 4) ∨
      (x = -1 ∧ y = 5) ∨
      (x = 1 ∧ y = 5) := by
    simp [normalized] at hn
    simp [det2, allowed] at ha hb
    omega
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨3, by decide⟩
  · exact ⟨4, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨6, by decide⟩
  · exact ⟨7, by decide⟩
  · exact ⟨8, by decide⟩
  · exact ⟨9, by decide⟩
  · exact ⟨10, by decide⟩
  · exact ⟨11, by decide⟩
  · exact ⟨12, by decide⟩

def c5_1Rows : Fin 9 → Row := ![(1,0), (1,5), (0,2), (1,2), (0,3), (1,3), (0,4), (0,5), (2,5)]
def c5_1Colors : Fin 9 → Fin 7 := ![0,1,2,6,3,6,4,5,3]
def c5_1PrimitiveColors : Fin 9 → Fin 4 := ![0,1,0,2,0,2,0,0,2]

theorem c5_1_color : ∀ i j : Fin 9, allowed (det2 (c5_1Rows i) (c5_1Rows j)) →
    c5_1Colors i = c5_1Colors j → c5_1Rows i = c5_1Rows j := by decide

theorem c5_1_primitive_color : ∀ i j : Fin 9, primitive (c5_1Rows i) →
    primitive (c5_1Rows j) → allowed (det2 (c5_1Rows i) (c5_1Rows j)) →
    c5_1PrimitiveColors i = c5_1PrimitiveColors j → c5_1Rows i = c5_1Rows j := by decide

theorem c5_1_cover (a : Row) (hn : normalized a)
    (ha : allowed (det2 (1,0) a)) (hb : allowed (det2 (1,5) a)) :
    ∃ i : Fin 9, c5_1Rows i = a := by
  rcases a with ⟨x,y⟩
  have h : (x = 1 ∧ y = 0) ∨
      (x = 1 ∧ y = 5) ∨
      (x = 0 ∧ y = 2) ∨
      (x = 1 ∧ y = 2) ∨
      (x = 0 ∧ y = 3) ∨
      (x = 1 ∧ y = 3) ∨
      (x = 0 ∧ y = 4) ∨
      (x = 0 ∧ y = 5) ∨
      (x = 2 ∧ y = 5) := by
    simp [normalized] at hn
    simp [det2, allowed] at ha hb
    omega
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨3, by decide⟩
  · exact ⟨4, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨6, by decide⟩
  · exact ⟨7, by decide⟩
  · exact ⟨8, by decide⟩

def c5_2Rows : Fin 8 → Row := ![(1,0), (2,5), (0,2), (2,3), (1,4), (2,4), (1,5), (3,5)]
def c5_2Colors : Fin 8 → Fin 7 := ![0,1,2,4,5,3,3,2]
def c5_2PrimitiveColors : Fin 8 → Fin 4 := ![0,1,0,2,3,0,2,2]

theorem c5_2_color : ∀ i j : Fin 8, allowed (det2 (c5_2Rows i) (c5_2Rows j)) →
    c5_2Colors i = c5_2Colors j → c5_2Rows i = c5_2Rows j := by decide

theorem c5_2_primitive_color : ∀ i j : Fin 8, primitive (c5_2Rows i) →
    primitive (c5_2Rows j) → allowed (det2 (c5_2Rows i) (c5_2Rows j)) →
    c5_2PrimitiveColors i = c5_2PrimitiveColors j → c5_2Rows i = c5_2Rows j := by decide

theorem c5_2_cover (a : Row) (hn : normalized a)
    (ha : allowed (det2 (1,0) a)) (hb : allowed (det2 (2,5) a)) :
    ∃ i : Fin 8, c5_2Rows i = a := by
  rcases a with ⟨x,y⟩
  have h : (x = 1 ∧ y = 0) ∨
      (x = 2 ∧ y = 5) ∨
      (x = 0 ∧ y = 2) ∨
      (x = 2 ∧ y = 3) ∨
      (x = 1 ∧ y = 4) ∨
      (x = 2 ∧ y = 4) ∨
      (x = 1 ∧ y = 5) ∨
      (x = 3 ∧ y = 5) := by
    simp [normalized] at hn
    simp [det2, allowed] at ha hb
    omega
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨3, by decide⟩
  · exact ⟨4, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨6, by decide⟩
  · exact ⟨7, by decide⟩

theorem card_le_of_chart {ι τ : Type*} [Fintype ι] (n : ℕ)
    (r : ι → Row) (chart : τ → Row) (color : τ → Fin n)
    (hinj : Function.Injective r) (hcover : ∀ i, ∃ t, chart t = r i)
    (hp : ∀ i j, allowed (det2 (r i) (r j)))
    (cert : ∀ s t, allowed (det2 (chart s) (chart t)) →
      color s = color t → chart s = chart t) : Fintype.card ι ≤ n := by
  classical
  choose f hf using hcover
  have h : Function.Injective (fun i => color (f i)) := by
    intro i j heq
    apply hinj
    rw [← hf i, ← hf j]
    apply cert (f i) (f j) _ heq
    rw [hf i, hf j]
    exact hp i j
  simpa using Fintype.card_le_of_injective _ h

theorem primitive_card_le_of_chart {ι τ : Type*} [Fintype ι] (n : ℕ)
    (r : ι → Row) (chart : τ → Row) (color : τ → Fin n)
    (hinj : Function.Injective r) (hcover : ∀ i, ∃ t, chart t = r i)
    (hprim : ∀ i, primitive (r i))
    (hp : ∀ i j, allowed (det2 (r i) (r j)))
    (cert : ∀ s t, primitive (chart s) → primitive (chart t) →
      allowed (det2 (chart s) (chart t)) →
      color s = color t → chart s = chart t) : Fintype.card ι ≤ n := by
  classical
  choose f hf using hcover
  have h : Function.Injective (fun i => color (f i)) := by
    intro i j heq
    apply hinj
    rw [← hf i, ← hf j]
    apply cert (f i) (f j)
    · rw [hf i]; exact hprim i
    · rw [hf j]; exact hprim j
    · rw [hf i, hf j]; exact hp i j
    · exact heq
  simpa using Fintype.card_le_of_injective _ h

theorem normalized_card_le_seven {ι : Type*} [Fintype ι]
    (r : ι → Row) (p t : ℤ)
    (hcase : (p = 3 ∧ t = 0) ∨ (p = 3 ∧ t = 1) ∨
      (p = 5 ∧ t = 0) ∨ (p = 5 ∧ t = 1) ∨ (p = 5 ∧ t = 2))
    (hinj : Function.Injective r) (hn : ∀ i, normalized (r i))
    (ha : ∀ i, allowed (det2 (1,0) (r i)))
    (hb : ∀ i, allowed (det2 (t,p) (r i)))
    (hp : ∀ i j, allowed (det2 (r i) (r j))) :
    Fintype.card ι ≤ 7 := by
  rcases hcase with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact card_le_of_chart 7 r c3_0Rows c3_0Colors hinj
      (fun i => c3_0_cover (r i) (hn i) (ha i) (hb i)) hp c3_0_color
  · exact card_le_of_chart 7 r c3_1Rows c3_1Colors hinj
      (fun i => c3_1_cover (r i) (hn i) (ha i) (hb i)) hp c3_1_color
  · exact card_le_of_chart 7 r c5_0Rows c5_0Colors hinj
      (fun i => c5_0_cover (r i) (hn i) (ha i) (hb i)) hp c5_0_color
  · exact card_le_of_chart 7 r c5_1Rows c5_1Colors hinj
      (fun i => c5_1_cover (r i) (hn i) (ha i) (hb i)) hp c5_1_color
  · exact card_le_of_chart 7 r c5_2Rows c5_2Colors hinj
      (fun i => c5_2_cover (r i) (hn i) (ha i) (hb i)) hp c5_2_color

theorem normalized_primitive_card_le_four {ι : Type*} [Fintype ι]
    (r : ι → Row) (p t : ℤ)
    (hcase : (p = 3 ∧ t = 0) ∨ (p = 3 ∧ t = 1) ∨
      (p = 5 ∧ t = 0) ∨ (p = 5 ∧ t = 1) ∨ (p = 5 ∧ t = 2))
    (hinj : Function.Injective r) (hn : ∀ i, normalized (r i))
    (ha : ∀ i, allowed (det2 (1,0) (r i)))
    (hb : ∀ i, allowed (det2 (t,p) (r i)))
    (hprim : ∀ i, primitive (r i))
    (hp : ∀ i j, allowed (det2 (r i) (r j))) :
    Fintype.card ι ≤ 4 := by
  rcases hcase with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact primitive_card_le_of_chart 4 r c3_0Rows c3_0PrimitiveColors hinj
      (fun i => c3_0_cover (r i) (hn i) (ha i) (hb i)) hprim hp c3_0_primitive_color
  · exact primitive_card_le_of_chart 4 r c3_1Rows c3_1PrimitiveColors hinj
      (fun i => c3_1_cover (r i) (hn i) (ha i) (hb i)) hprim hp c3_1_primitive_color
  · exact primitive_card_le_of_chart 4 r c5_0Rows c5_0PrimitiveColors hinj
      (fun i => c5_0_cover (r i) (hn i) (ha i) (hb i)) hprim hp c5_0_primitive_color
  · exact primitive_card_le_of_chart 4 r c5_1Rows c5_1PrimitiveColors hinj
      (fun i => c5_1_cover (r i) (hn i) (ha i) (hb i)) hprim hp c5_1_primitive_color
  · exact primitive_card_le_of_chart 4 r c5_2Rows c5_2PrimitiveColors hinj
      (fun i => c5_2_cover (r i) (hn i) (ha i) (hb i)) hprim hp c5_2_primitive_color

#print axioms c3_0_color
#print axioms c3_0_primitive_color
#print axioms c3_0_cover
#print axioms c3_1_color
#print axioms c3_1_primitive_color
#print axioms c3_1_cover
#print axioms c5_0_color
#print axioms c5_0_primitive_color
#print axioms c5_0_cover
#print axioms c5_1_color
#print axioms c5_1_primitive_color
#print axioms c5_1_cover
#print axioms c5_2_color
#print axioms c5_2_primitive_color
#print axioms c5_2_cover
#print axioms card_le_of_chart
#print axioms primitive_card_le_of_chart
#print axioms normalized_card_le_seven
#print axioms normalized_primitive_card_le_four

end W112.ModularCircuit.RankTwoBoundFive
