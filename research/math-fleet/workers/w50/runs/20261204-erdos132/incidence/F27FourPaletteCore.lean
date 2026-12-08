import Mathlib

namespace W50.F27FourPalette

/-- Bounded target-clique search. The length guard is a proof-relevant pruning rule. -/
def hasClique {α : Type*} (adj : α → α → Bool) : ℕ → ℕ → List α → Bool
  | _, 0, _ => true
  | 0, _+1, _ => false
  | _+1, _+1, [] => false
  | f+1, k+1, a::xs =>
    if k+1 ≤ (a::xs).length then
      hasClique adj f k (xs.filter (adj a)) || hasClique adj f (k+1) xs
    else false

theorem card_le_length {α : Type*} [DecidableEq α] (S : Finset α) (L : List α)
    (hS : ∀ x ∈ S, x ∈ L) : S.card ≤ L.length := by
  have h : S ⊆ L.toFinset := by
    intro x hx
    exact List.mem_toFinset.mpr (hS x hx)
  exact (Finset.card_le_card h).trans List.toFinset_card_le

theorem search_complete {α : Type*} [DecidableEq α] (adj : α → α → Bool)
    (fuel k : ℕ) (L : List α) (S : Finset α)
    (hL : L.length ≤ fuel) (hk : k ≤ S.card)
    (hS : ∀ x ∈ S, x ∈ L)
    (hA : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → adj x y = true) :
    hasClique adj fuel k L = true := by
  induction fuel generalizing k L S with
  | zero =>
    cases k with
    | zero => rfl
    | succ k =>
      have hh := card_le_length S L hS
      omega
  | succ f ih =>
    cases k with
    | zero => rfl
    | succ k =>
      cases L with
      | nil =>
        have hh := card_le_length S ([] : List α) hS
        simp at hh
        omega
      | cons a xs =>
        have hf : xs.length ≤ f := by simpa using hL
        have hlen := hk.trans (card_le_length S (a::xs) hS)
        rw [hasClique, if_pos hlen]
        by_cases ha : a ∈ S
        · let R := S.erase a
          have hmem : ∀ x ∈ R, x ∈ xs.filter (adj a) := by
            intro x hx
            have hx' := Finset.mem_erase.mp hx
            have hm := (List.mem_cons.mp (hS x hx'.2)).resolve_left hx'.1
            exact List.mem_filter.mpr ⟨hm,hA a ha x hx'.2 (Ne.symm hx'.1)⟩
          have hcl : ∀ x ∈ R, ∀ y ∈ R, x ≠ y → adj x y = true := by
            intro x hx y hy hxy
            exact hA x (Finset.mem_erase.mp hx).2 y (Finset.mem_erase.mp hy).2 hxy
          have hc : R.card = S.card - 1 := Finset.card_erase_of_mem ha
          have hkr : k ≤ R.card := by omega
          have hl : (xs.filter (adj a)).length ≤ f := (List.length_filter_le _ _).trans hf
          rw [ih k (xs.filter (adj a)) R hl hkr hmem hcl]
          rfl
        · have hmem : ∀ x ∈ S, x ∈ xs := by
            intro x hx
            rcases List.mem_cons.mp (hS x hx) with h | h
            · subst x
              exact False.elim (ha hx)
            · exact h
          rw [ih (k+1) xs S hf hk hmem hA]
          simp

abbrev Scalar := ZMod 3
abbrev F27Model := Scalar × Scalar × Scalar
abbrev Point := F27Model × F27Model

/-- Multiplication modulo T^3-T-1 in the coefficient basis 1,T,T^2. -/
def mul27 (a b : F27Model) : F27Model :=
  let x := a.1
  let y := a.2.1
  let z := a.2.2
  let u := b.1
  let v := b.2.1
  let w := b.2.2
  let c3 := y*w+z*v
  let c4 := z*w
  (x*u+c3, x*v+y*u+c3+c4, x*w+y*v+z*u+c4)

def code27 (a : F27Model) : ℕ := a.1.val+3*a.2.1.val+9*a.2.2.val

/-- Split form xy or anisotropic x^2+y^2 (minus one is nonsquare in F27). -/
def norm27 (split : Bool) (p : Point) : ℕ :=
  code27 (if split then mul27 p.1 p.2 else mul27 p.1 p.1 + mul27 p.2 p.2)

def scalars : List Scalar := [0,1,2]
def allField : List F27Model := scalars.product (scalars.product scalars)
def allPoints : List Point := allField.product allField

theorem scalar_complete (x : Scalar) : x ∈ scalars := by fin_cases x <;> decide

theorem field_complete (x : F27Model) : x ∈ allField := by
  rcases x with ⟨a,b,c⟩
  simp [allField, scalar_complete]

theorem points_complete (x : Point) : x ∈ allPoints := by
  rcases x with ⟨a,b⟩
  simp [allPoints, field_complete]

def IsPalette (split : Bool) (A : Finset Point) (P : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, a ≠ b → norm27 split (a-b) ∈ P

def neighbors (split : Bool) (P : Finset ℕ) : List Point :=
  allPoints.filter (fun x => decide (norm27 split x ∈ P))

def adjacent (split : Bool) (P : Finset ℕ) (x y : Point) : Bool :=
  decide (norm27 split (x-y) ∈ P)

theorem of_search (split : Bool) (P : Finset ℕ) (A : Finset Point)
    (hA : IsPalette split A P)
    (hmax : hasClique (adjacent split P) 729 9 (neighbors split P) = false) :
    A.card ≤ 9 := by
  by_contra hn
  have hp : 0 < A.card := by omega
  obtain ⟨a,ha⟩ := Finset.card_pos.mp hp
  let f : Point ↪ Point := ⟨fun x => x-a, by
    intro x y h
    change x-a=y-a at h
    calc
      x=(x-a)+a := by abel
      _=(y-a)+a := by rw [h]
      _=y := by abel⟩
  let S := (A.erase a).map f
  have hc : S.card=A.card-1 := by
    simp [S,Finset.card_erase_of_mem ha]
  have hm : ∀ x ∈ S, x ∈ neighbors split P := by
    intro x hx
    rcases Finset.mem_map.mp hx with ⟨z,hz,rfl⟩
    have hz' := Finset.mem_erase.mp hz
    apply List.mem_filter.mpr
    refine ⟨points_complete _,?_⟩
    change decide (norm27 split (z-a) ∈ P)=true
    exact decide_eq_true (hA z hz'.2 a ha hz'.1)
  have hcl : ∀ x ∈ S, ∀ y ∈ S, x≠y → adjacent split P x y=true := by
    intro x hx y hy hxy
    rcases Finset.mem_map.mp hx with ⟨u,hu,rfl⟩
    rcases Finset.mem_map.mp hy with ⟨v,hv,rfl⟩
    have huv : u≠v := by
      intro he
      subst v
      exact hxy rfl
    have hd : f u-f v=u-v := by
      change u-a-(v-a)=u-v
      abel
    unfold adjacent
    rw [hd]
    exact decide_eq_true (hA u (Finset.mem_erase.mp hu).2 v (Finset.mem_erase.mp hv).2 huv)
  have hlen : allPoints.length = 729 := by decide
  have hl : (neighbors split P).length≤729 := by
    exact (List.length_filter_le _ _).trans hlen.le
  have hk : 9 ≤ S.card := by omega
  have hh := search_complete (adjacent split P) 729 9 (neighbors split P) S hl hk hm hcl
  rw [hmax] at hh
  contradiction

end W50.F27FourPalette
#print axioms W50.F27FourPalette.search_complete
#print axioms W50.F27FourPalette.points_complete
#print axioms W50.F27FourPalette.of_search
