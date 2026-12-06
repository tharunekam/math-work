import FourFinite
import FivePacking
import PatternReduction
import Mathlib.Tactic.Choose
import Mathlib.Data.Finset.Max

set_option autoImplicit false

namespace A154258.Five
open Nat
open A154258.CommonPattern

private theorem four_offset_start (y : ℕ) (h : ∀ i, i<4 → Offset (y+i)) : y=0 := by
  obtain ⟨s,hs⟩ : ∃ s, y+2=fib s := by
    rcases h 2 (by decide) with eq | hit
    · omega
    · exact hit
  obtain ⟨t,ht⟩ : ∃ t, y+3=fib t := by
    rcases h 3 (by decide) with eq | hit
    · omega
    · exact hit
  have cap := near_ordinary_upper (i:=s) (j:=t) (by omega) (by omega)
  have excludes (n : ℕ) (lo : n≤13) (hit : Offset n) :
      n≠4 ∧ n≠6 ∧ n≠7 ∧ n≠9 ∧ n≠10 ∧ n≠11 := by
    rcases hit with rfl | ⟨i,rfl⟩
    · decide
    · have ix : i≤7 := by
        by_contra! more
        have m := fib_mono (show 8≤i by omega)
        change 21≤fib i at m
        omega
      interval_cases i <;> decide
  have e0 := excludes y (by omega) (h 0 (by decide))
  have e1 := excludes (y+1) (by omega) (h 1 (by decide))
  have e2 := excludes (y+2) (by omega) (h 2 (by decide))
  have e3 := excludes (y+3) (by omega) (h 3 (by decide))
  omega

private theorem big_rows_separated {a b : ℕ} (ha : 17≤a) (hlt : a<b) :
    fib a+445<fib b := by
  have lo := fib_mono (show 16≤a-1 by omega)
  change 987≤fib (a-1) at lo
  have step := @Nat.fib_add_two (a-1)
  rw [show a-1+2=a+1 by omega, show a-1+1=a by omega] at step
  have up := fib_mono (show a+1≤b by omega)
  omega

private theorem large_four {x : ℕ} (large : 1500≤x) (all : ∀ i, i<4 → Eligible (x+i)) :
    ∃ t, 4≤t ∧ Odd (fib t) ∧ x=fib t^2 := by
  classical
  have each (j : Fin 4) := all (j:ℕ) j.isLt
  choose s t hs ht odd et using each
  have eq (j : Fin 4) : value s t j=x+j.val := et j
  obtain ⟨c,_,top⟩ := Finset.exists_max_image Finset.univ t Finset.univ_nonempty
  have maxcol (j : Fin 4) : t j≤t c := top j (Finset.mem_univ _)
  have close (i j : Fin 4) : value s t i≤value s t j+3 := by
    rw [eq,eq]
    have := i.isLt
    omega
  by_cases high : 8<t c
  · have shape := at_max_square s t c 8 3 (by decide) (by decide) high hs ht maxcol close
    let H:=fib (t c)^2
    have offsets (i : Fin 4) : x+i.val=H ∨ ∃ a, x+i.val=H+fib a := by
      rcases shape i with exactH | ⟨a,_,hit⟩
      · exact Or.inl ((eq i).symm.trans exactH)
      · exact Or.inr ⟨a,(eq i).symm.trans hit⟩
    have first := offsets 0
    change x+0=H ∨ ∃ a, x+0=H+fib a at first
    have origin : H≤x := by rcases first with e | ⟨a,e⟩ <;> omega
    have zero : x-H=0 := by
      apply four_offset_start
      intro i hi
      rcases offsets ⟨i,hi⟩ with e | ⟨j,e⟩
      · change x+i=H at e
        exact Or.inl (by omega)
      · change x+i=H+fib j at e
        exact Or.inr ⟨j,by omega⟩
    have xc : x=fib (t c)^2 := by change x=H; omega
    have one := et (2 : Fin 4)
    change fib (s 2)+fib (t 2)^2=x+2 at one
    have key : t 2=t c := by
      by_contra unequal
      have less : t 2<t c := lt_of_le_of_ne (maxcol _) unequal
      let u:=t c-6
      have ec : t c=u+6 := by dsimp [u]; omega
      have pos : 1≤u := by omega
      have cap := fib_mono (show 5≤u+2 by omega)
      change 5≤fib (u+2) at cap
      have src := et c
      change fib (s c)+fib (t c)^2=x+c.val at src
      have ci := c.isLt
      have ne : c.val≠2 := by
        intro same
        have id : c=(2:Fin 4) := Fin.ext same
        exact unequal (congrArg t id.symm)
      rw [ec] at src xc less
      have alt := A154258.ShiftDifference.near_large u (s c) (t 2) (s 2)
        pos (hs c) (ht 2) (hs 2) less (by omega) (by omega)
      rcases alt with e | e <;> omega
    rw [key] at one
    have two : fib (s 2)=2 := by omega
    have parity := odd (2:Fin 4)
    rw [key,two] at parity
    rcases parity with ⟨k,hk⟩ | hit
    · omega
    · exact ⟨t c,by omega,hit,xc⟩
  · have smallSquare (i : Fin 4) : fib (t i)^2≤441 := by
      have le := fib_mono (show t i≤8 from le_trans (maxcol i) (by omega))
      change fib (t i)≤21 at le
      simpa only [pow_two] using Nat.mul_le_mul le le
    have bigrow (i : Fin 4) : 17≤s i := by
      by_contra! low
      have bound := fib_mono (show s i≤16 by omega)
      change fib (s i)≤987 at bound
      have a := smallSquare i
      have b := et i
      omega
    have z := et (0:Fin 4)
    have o := et (1:Fin 4)
    change fib (s 0)+fib (t 0)^2=x+0 at z
    change fib (s 1)+fib (t 1)^2=x+1 at o
    have a := smallSquare 0
    have b := smallSquare 1
    have rows : s 0=s 1 := by
      rcases lt_trichotomy (s 0) (s 1) with lt | eqr | gt
      · have g := big_rows_separated (bigrow 0) lt
        omega
      · exact eqr
      · have g := big_rows_separated (bigrow 1) gt
        omega
    rw [rows] at z
    have positive := fib_pos.mpr (show 0<t 0 by have := ht 0; omega)
    obtain ⟨e,f⟩ := nearby_squares positive (show fib (t 0)^2<fib (t 1)^2 by omega) (by omega)
    rw [e] at z
    rw [f] at o
    omega

theorem four_forward {x : ℕ} (all : ∀ i, i<4 → Eligible (x+i)) :
    x=2 ∨ x=3 ∨ x=4 ∨ ∃ t, 4≤t ∧ Odd (fib t) ∧ x=fib t^2 := by
  by_cases small : x<1500
  · rcases bounded_four small all with h | h | h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr ⟨4,by decide,⟨1,rfl⟩,h⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨5,by decide,⟨2,rfl⟩,h⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨7,by decide,⟨6,rfl⟩,h⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨8,by decide,⟨10,rfl⟩,h⟩))
  · exact Or.inr (Or.inr (Or.inr (large_four (by omega) all)))

theorem even_four_iff (x : ℕ) (he : Even x) :
    (∀ i, i<4 → Eligible (x+i)) ↔ x=2 ∨ x=4 := by
  constructor
  · intro h
    rcases he with ⟨k,hk⟩
    rcases four_forward h with h | h | h | ⟨t,_,⟨u,hu⟩,hx⟩
    · exact Or.inl h
    · omega
    · exact Or.inr h
    · have e : fib t^2=2*(2*u^2+2*u)+1 := by rw [hu]; ring
      omega
  · intro e i hi
    exact eligible_small (by omega) (by omega)

#print axioms four_forward
#print axioms even_four_iff
end A154258.Five
