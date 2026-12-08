import Mathlib

namespace W50.F9FourPalette

/-- Disjoint difference classes give an injective difference map from the product. -/
theorem packing {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A B : Finset G) (P : G → Prop)
    (hA : ∀ a ∈ A, ∀ a' ∈ A, a ≠ a' → P (a-a'))
    (hB : ∀ b ∈ B, ∀ b' ∈ B, b ≠ b' → ¬ P (b-b')) :
    A.card * B.card ≤ Fintype.card G := by
  let f : (↥A × ↥B) → G := fun p => p.1.val - p.2.val
  have hf : Function.Injective f := by
    intro u v huv
    change u.1.val-u.2.val = v.1.val-v.2.val at huv
    have he : u.1.val-v.1.val = u.2.val-v.2.val := by
      calc
        _ = (u.1.val-u.2.val)-(v.1.val-v.2.val)+(u.2.val-v.2.val) := by abel
        _ = _ := by rw [huv, sub_self, zero_add]
    by_cases h : u.1.val=v.1.val
    · have hh : u.2.val=v.2.val := by
        rw [h,sub_self] at he
        exact sub_eq_zero.mp he.symm
      exact Prod.ext (Subtype.ext h) (Subtype.ext hh)
    · have hh : u.2.val≠v.2.val := by
        intro hh
        rw [hh,sub_self] at he
        exact h (sub_eq_zero.mp he)
      have hn := hB u.2.val u.2.property v.2.val v.2.property hh
      rw [← he] at hn
      exact False.elim (hn (hA u.1.val u.1.property v.1.val v.1.property h))
  simpa only [Fintype.card_prod, Fintype.card_coe] using Fintype.card_le_of_injective f hf

/-- A simple exhaustive clique recurrence, with no native evaluator. -/
def maxClique {α : Type*} (adj : α → α → Bool) : ℕ → List α → ℕ
  | 0, _ => 0
  | _+1, [] => 0
  | f+1, a::xs => max (1+maxClique adj f (xs.filter (adj a))) (maxClique adj f xs)

theorem clique_le {α : Type*} [DecidableEq α] (adj : α → α → Bool)
    (fuel : ℕ) (L : List α) (S : Finset α)
    (hL : L.length ≤ fuel)
    (hS : ∀ x ∈ S, x ∈ L)
    (hA : ∀ x ∈ S, ∀ y ∈ S, x≠y → adj x y = true) :
    S.card ≤ maxClique adj fuel L := by
  induction fuel generalizing L S with
  | zero =>
    have hlen : L.length=0 := by omega
    have hnil : L=[] := List.length_eq_zero_iff.mp hlen
    subst L
    have he : S=∅ := by
      ext x
      constructor
      · intro hx
        have hh := hS x hx
        simp at hh
      · simp
    simp [he,maxClique]
  | succ f ih =>
    cases L with
    | nil =>
      have he : S=∅ := by
        ext x
        constructor
        · intro hx
          have hh := hS x hx
          simp at hh
        · simp
      simp [he,maxClique]
    | cons a xs =>
      have hf : xs.length≤f := by simpa using hL
      by_cases ha : a ∈ S
      · let R := S.erase a
        have hmem : ∀ x ∈ R, x ∈ xs.filter (adj a) := by
          intro x hx
          have hx' := Finset.mem_erase.mp hx
          have hm : x ∈ xs := (List.mem_cons.mp (hS x hx'.2)).resolve_left hx'.1
          exact List.mem_filter.mpr ⟨hm,hA a ha x hx'.2 (Ne.symm hx'.1)⟩
        have hcl : ∀ x ∈ R, ∀ y ∈ R, x≠y → adj x y=true := by
          intro x hx y hy hxy
          exact hA x (Finset.mem_erase.mp hx).2 y (Finset.mem_erase.mp hy).2 hxy
        have hl : (xs.filter (adj a)).length≤f := (List.length_filter_le _ _).trans hf
        have hrec := ih (xs.filter (adj a)) R hl hmem hcl
        have hc : R.card = S.card-1 := Finset.card_erase_of_mem ha
        have hp : 0<S.card := Finset.card_pos.mpr ⟨a,ha⟩
        have hbound : S.card ≤ 1+maxClique adj f (xs.filter (adj a)) := by omega
        exact hbound.trans (le_max_left _ _)
      · have hmem : ∀ x ∈ S, x ∈ xs := by
          intro x hx
          rcases List.mem_cons.mp (hS x hx) with h | h
          · subst x
            exact False.elim (ha hx)
          · exact h
        exact (ih xs S hf hmem hA).trans (le_max_right _ _)

abbrev F9Model := ZMod 3 × ZMod 3
abbrev Point := F9Model × F9Model

def mul9 (x y : F9Model) : F9Model :=
  (x.1*y.1-x.2*y.2,x.1*y.2+x.2*y.1)

def code9 (x : F9Model) : Fin 9 :=
  ⟨x.1.val+3*x.2.val, by
    have h₁ := ZMod.val_lt x.1
    have h₂ := ZMod.val_lt x.2
    omega⟩

def point (i : ℕ) : Point :=
  ((((i/9%3 : ℕ) : ZMod 3), ((i/27%3 : ℕ) : ZMod 3)),
    (((i%3 : ℕ) : ZMod 3), ((i/3%3 : ℕ) : ZMod 3)))

def norm9 (p : Point) : Fin 9 :=
  code9 (mul9 p.1 p.1 - mul9 (1,1) (mul9 p.2 p.2))

def IsPalette (S : Finset Point) (P : Finset (Fin 9)) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a ≠ b → norm9 (a-b) ∈ P

theorem of_packing (P : Finset (Fin 9)) (A B : Finset Point)
    (hA : IsPalette A P) (hB : B.card = 9)
    (h : ∀ a ∈ B, ∀ b ∈ B, a≠b → norm9 (a-b) ∉ P) :
    A.card ≤ 9 := by
  have hh := packing A B (fun v => norm9 v ∈ P) hA h
  have hc : Fintype.card Point = 81 := by decide
  rw [hB,hc] at hh
  omega

def allPoints : List Point := (List.range 81).map point

set_option maxRecDepth 16384 in
theorem points_complete : ∀ x : Point, x∈allPoints := by decide

def neighbors (P : Finset (Fin 9)) : List Point :=
  allPoints.filter (fun v => decide (norm9 v ∈ P))

def adjacent (P : Finset (Fin 9)) (x y : Point) : Bool :=
  decide (norm9 (x-y) ∈ P)

/-- Translation by a chosen anchor reduces the bound to its neighborhood. -/
theorem of_search (P : Finset (Fin 9)) (A : Finset Point)
    (hA : IsPalette A P)
    (hmax : maxClique (adjacent P) 81 (neighbors P) ≤ 8) :
    A.card ≤ 9 := by
  by_contra hn
  have hp : 0<A.card := by omega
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
  have hm : ∀ x ∈ S, x∈neighbors P := by
    intro x hx
    rcases Finset.mem_map.mp hx with ⟨z,hz,rfl⟩
    have hz' := Finset.mem_erase.mp hz
    apply List.mem_filter.mpr
    refine ⟨points_complete _,?_⟩
    change decide (norm9 (z-a) ∈ P)=true
    exact decide_eq_true (hA z hz'.2 a ha hz'.1)
  have hcl : ∀ x ∈ S, ∀ y ∈ S, x≠y → adjacent P x y=true := by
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
  have hl : (neighbors P).length≤81 := by
    exact (List.length_filter_le _ _).trans (by simp [allPoints])
  have hh := clique_le (adjacent P) 81 (neighbors P) S hl hm hcl
  omega

end W50.F9FourPalette
#print axioms W50.F9FourPalette.packing
#print axioms W50.F9FourPalette.clique_le
#print axioms W50.F9FourPalette.of_packing
#print axioms W50.F9FourPalette.points_complete
#print axioms W50.F9FourPalette.of_search
