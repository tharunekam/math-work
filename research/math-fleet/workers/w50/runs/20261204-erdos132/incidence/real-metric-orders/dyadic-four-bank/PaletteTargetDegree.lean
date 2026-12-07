import Mathlib
import PlanarGram

namespace Erdos132.PaletteTargetDegree

open Erdos132.PlanarGram
open Finset

def integerGram (a b c d e f : ℤ) : ℤ :=
  let u := a+b-d
  let v := a+c-e
  let w := b+c-f
  8*a*b*c+2*u*v*w-2*a*w^2-2*b*v^2-2*c*u^2

theorem physical {o x y z : Plane} {a b c d e f : ℤ}
    (h₁ : sqDist o x=(a:ℝ)) (h₂ : sqDist o y=(b:ℝ)) (h₃ : sqDist o z=(c:ℝ))
    (h₄ : sqDist x y=(d:ℝ)) (h₅ : sqDist x z=(e:ℝ)) (h₆ : sqDist y z=(f:ℝ)) :
    integerGram a b c d e f=0 := by
  have G := gram_eq_zero o x y z
  rw [h₁,h₂,h₃,h₄,h₅,h₆] at G
  unfold integerGram
  apply Int.cast_injective (α := ℝ)
  push_cast
  dsimp [gramPolynomial] at G
  linear_combination G

def dyadic (i : Fin 6) : ℤ := ![1,3,4,7,9,12] i
def ternary (i : Fin 5) : ℤ := ![1,3,4,7,9] i
def exceptional (i : Fin 4) : ℤ := ![1,3,7,9] i

theorem no_three_dyadic : ∀ i j k : Fin 6, integerGram 9 9 9 (dyadic i) (dyadic j) (dyadic k) ≠ 0 := by
  decide +kernel

theorem no_three_ternary : ∀ i j k : Fin 5, integerGram 4 4 4 (ternary i) (ternary j) (ternary k) ≠ 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem no_fifth : ∀ i j k x y z t : Fin 4,
    let a := exceptional i
    let b := exceptional j
    let c := exceptional k
    let X := exceptional x
    let Y := exceptional y
    let Z := exceptional z
    let T := exceptional t
    integerGram 7 7 7 a b c = 0 →
    integerGram 7 7 X a Y Z = 0 →
    integerGram 7 7 X b Y T = 0 →
    integerGram 7 7 X c Z T = 0 →
    integerGram a b Y c Z T ≠ 0 := by decide +kernel

def fits {N : ℕ} (S : Finset Plane) (P : Fin N → ℤ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x≠y → ∃ i, sqDist x y=(P i:ℝ)

noncomputable def atSquare (S : Finset Plane) (o : Plane) (r : ℤ) : Finset Plane := by
  classical
  exact S.filter (fun x => sqDist o x=(r:ℝ))

theorem cap_of_gram {N : ℕ} {P : Fin N → ℤ} {r : ℤ} {S : Finset Plane}
    (cap : ∀ i j k, integerGram r r r (P i) (P j) (P k)≠0)
    (measures : fits S P) (o : Plane) : (atSquare S o r).card ≤ 2 := by
  classical
  by_contra! big
  obtain ⟨x,y,z,hx,hy,hz,xy,xz,yz⟩ := Finset.two_lt_card_iff.mp big
  obtain ⟨mx,ex⟩ := Finset.mem_filter.mp hx
  obtain ⟨my,ey⟩ := Finset.mem_filter.mp hy
  obtain ⟨mz,ez⟩ := Finset.mem_filter.mp hz
  obtain ⟨i,ei⟩ := measures x mx y my xy
  obtain ⟨j,ej⟩ := measures x mx z mz xz
  obtain ⟨k,ek⟩ := measures y my z mz yz
  exact cap i j k (physical ex ey ez ei ej ek)

theorem dyadic_target {S : Finset Plane} (measures : fits S dyadic) (o : Plane) :
    (atSquare S o 9).card ≤ 2 :=
  cap_of_gram no_three_dyadic measures o

theorem ternary_target {S : Finset Plane} (measures : fits S ternary) (o : Plane) :
    (atSquare S o 4).card ≤ 2 :=
  cap_of_gram no_three_ternary measures o

/-- A degree-three target-7 observer has no fifth site in the exceptional palette. -/
theorem exceptional_small {S : Finset Plane} (measures : fits S exceptional)
    {o : Plane} (ho : o∈S) (rich : 2 < (atSquare S o 7).card) : S.card ≤ 4 := by
  classical
  obtain ⟨x,y,z,hx,hy,hz,xy,xz,yz⟩ := Finset.two_lt_card_iff.mp rich
  obtain ⟨mx,ex⟩ := Finset.mem_filter.mp hx
  obtain ⟨my,ey⟩ := Finset.mem_filter.mp hy
  obtain ⟨mz,ez⟩ := Finset.mem_filter.mp hz
  obtain ⟨i,ei⟩ := measures x mx y my xy
  obtain ⟨j,ej⟩ := measures x mx z mz xz
  obtain ⟨k,ek⟩ := measures y my z mz yz
  have sub : S ⊆ {o,x,y,z} := by
    intro w hw
    by_contra outside
    have N : w≠o ∧ w≠x ∧ w≠y ∧ w≠z := by
      simpa [Finset.mem_insert,Finset.mem_singleton,not_or] using outside
    obtain ⟨u,eu⟩ := measures o ho w hw (Ne.symm N.1)
    obtain ⟨v,ev⟩ := measures x mx w hw (Ne.symm N.2.1)
    obtain ⟨a,ea⟩ := measures y my w hw (Ne.symm N.2.2.1)
    obtain ⟨b,eb⟩ := measures z mz w hw (Ne.symm N.2.2.2)
    exact no_fifth i j k u v a b (physical ex ey ez ei ej ek)
      (physical ex ey eu ei ev ea) (physical ex ez eu ej ev eb)
      (physical ey ez eu ek ea eb) (physical ei ej ev ek ea eb)
  have bound := Finset.card_le_card sub
  have h₁ := card_insert_le o ({x,y,z} : Finset Plane)
  have h₂ := card_insert_le x ({y,z} : Finset Plane)
  have h₃ := card_insert_le y ({z} : Finset Plane)
  rw [card_singleton] at h₃
  omega

theorem exceptional_shape : ∀ i j k : Fin 4,
    integerGram 7 7 7 (exceptional i) (exceptional j) (exceptional k)=0 →
    (if exceptional i=7 then 1 else 0) + (if exceptional j=7 then 1 else 0) +
      (if exceptional k=7 then 1 else 0) = (1:ℕ) := by decide +kernel

#print axioms physical
#print axioms no_three_dyadic
#print axioms no_three_ternary
#print axioms no_fifth
#print axioms dyadic_target
#print axioms ternary_target
#print axioms exceptional_small
#print axioms exceptional_shape

end Erdos132.PaletteTargetDegree
