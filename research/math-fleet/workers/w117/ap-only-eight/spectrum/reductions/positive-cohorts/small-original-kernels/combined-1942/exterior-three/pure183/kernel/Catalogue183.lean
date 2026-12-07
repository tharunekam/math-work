import Shape4095
import Shape7039
import Shape8062
import Shape8126
import Shape8159

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace W117Catalogue183
open W117Pure183

def sites : List (Nat × Nat) := [(0,0),(1,1),(2,3),(3,4),(4,9),(5,10),(6,12),(7,13),(8,27),(9,28),(10,30),(11,34),(12,39)]
def seedList (mask : Nat) : List Nat := ((sites.filter fun p => mask.testBit p.1).map Prod.snd)

def Realizes (n m : Nat) : Prop := ∃ f : Nat → Bool, Legal n f ∧ ∀ x ∈ seedList m, f x = true
def sub (a b : Nat) : Bool := (a &&& b) == a

private theorem bit_included {x y : Nat} (h : sub x y = true) {i : Nat}
    (bit : x.testBit i = true) : y.testBit i = true := by
  have eq : x &&& y = x := beq_iff_eq.mp h
  have e := congrArg (fun n : Nat => n.testBit i) eq
  simpa [Nat.testBit_and, bit] using e

theorem weaken {n a b : Nat} (submask : sub a b = true) (hb : Realizes n b) : Realizes n a := by
  obtain ⟨f,legal,red⟩ := hb
  refine ⟨f, legal, ?_⟩
  intro x hx
  obtain ⟨p,hm,he⟩ := List.mem_map.mp hx
  obtain ⟨hin,bit⟩ := List.mem_filter.mp hm
  apply red x
  exact List.mem_map.mpr ⟨p,List.mem_filter.mpr ⟨hin,bit_included submask bit⟩,he⟩

def boardValid (n m : Nat) : Bool :=
  (List.range n).all fun j =>
    let d := j+1
    ((List.range (n-2*d)).all fun a =>
      !(m.testBit a && m.testBit (a+d) && m.testBit (a+2*d))) &&
    ((List.range (n-16*d)).all fun a =>
      (List.range 17).any fun t => m.testBit (a+t*d))

theorem boardValid_sound (n m : Nat) (ok : boardValid n m = true) : Legal n m.testBit := by
  constructor
  · intro a d hd ha h0 h1 h2
    have eq : d-1+1=d := by omega
    have hh := List.all_eq_true.mp ok (d-1) (List.mem_range.mpr (by omega))
    simp only [eq] at hh
    have atA := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hh).1 a (List.mem_range.mpr (by omega))
    simp [h0,h1,h2] at atA
  · intro a d hd ha
    have eq : d-1+1=d := by omega
    have hh := List.all_eq_true.mp ok (d-1) (List.mem_range.mpr (by omega))
    simp only [eq] at hh
    have atA := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hh).2 a (List.mem_range.mpr (by omega))
    obtain ⟨t,ht,red⟩ := List.any_eq_true.mp atA
    exact ⟨t,List.mem_range.mp ht,red⟩

def works (n seed board : Nat) : Bool :=
  boardValid n board && (seedList seed).all board.testBit

theorem works_sound {n seed board : Nat} (h : works n seed board = true) : Realizes n seed := by
  obtain ⟨v,s⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨board.testBit, boardValid_sound n board v, List.all_eq_true.mp s⟩

def minimal : List Nat := [4095,7039,8062,8126,8159]
def models : List (Nat × Nat) := [(3071,0x201004a020044a0009004001080020100051800361b),(3967,0x1b00020050000a04000280340004002000c5800161b),(4031,0x2000100600040a000440d0002110008001002c5800261b),(4063,0x200401009802000401328010680004002000c5800321b),(4094,0x6100080400028100026020009030004042000c5800361a),(6143,0x400040008016004020098004820001400200885800361b),(7103,0x1810004300240006848000a10004002008d1800261b),(7135,0x6000240401008900042028000412005002008c1800321b),(7166,0x81000804200c04003008200302004002008c1800361a),(7679,0x8000d000090060400d008002804010008c4800361b),(7935,0x806000200940800410108012004002008c5000361b),(7999,0x81080020014000640800881000400200845880061b),(8031,0x40022d0000811000420005003008000408c5800121b),(8095,0x4200c080010000805a0044003008000408c5800221b),(8158,0x6000240401008900042028000412005002008c5800321a),(8175,0x84010000b10020681100100280004002008c5800341b),(8183,0x4400080300021601900100280004002008c5800360b),(8187,0x1810820200140006410008812004002008c58003613),(8189,0x1012802200948000510208012004002008c58003619)]
def forbidden (s : Nat) : Bool := minimal.any (fun t => sub t s)
def covered (s : Nat) : Bool := forbidden s || models.any (fun p => sub s p.1)

private theorem impossible4095 : ¬ Realizes 183 4095 := by
  rintro ⟨f,legal,h⟩
  apply W117Shape4095.excluded f legal
  have eq : seedList 4095 = W117Shape4095.seed := by decide +kernel
  simpa only [← eq] using h

private theorem impossible7039 : ¬ Realizes 183 7039 := by
  rintro ⟨f,legal,h⟩
  apply W117Shape7039.excluded f legal
  have eq : seedList 7039 = W117Shape7039.seed := by decide +kernel
  simpa only [← eq] using h

private theorem impossible8062 : ¬ Realizes 183 8062 := by
  rintro ⟨f,legal,h⟩
  apply W117Shape8062.excluded f legal
  have eq : seedList 8062 = W117Shape8062.seed := by decide +kernel
  simpa only [← eq] using h

private theorem impossible8126 : ¬ Realizes 183 8126 := by
  rintro ⟨f,legal,h⟩
  apply W117Shape8126.excluded f legal
  have eq : seedList 8126 = W117Shape8126.seed := by decide +kernel
  simpa only [← eq] using h

private theorem impossible8159 : ¬ Realizes 183 8159 := by
  rintro ⟨f,legal,h⟩
  apply W117Shape8159.excluded f legal
  have eq : seedList 8159 = W117Shape8159.seed := by decide +kernel
  simpa only [← eq] using h

private theorem impossible (m : Nat) (hm : m ∈ minimal) : ¬ Realizes 183 m := by
  simp only [minimal,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact impossible4095
  · exact impossible7039
  · exact impossible8062
  · exact impossible8126
  · exact impossible8159

private theorem model0 : Realizes 183 3071 :=
  works_sound (board := 0x201004a020044a0009004001080020100051800361b) (by decide +kernel)
private theorem model1 : Realizes 183 3967 :=
  works_sound (board := 0x1b00020050000a04000280340004002000c5800161b) (by decide +kernel)
private theorem model2 : Realizes 183 4031 :=
  works_sound (board := 0x2000100600040a000440d0002110008001002c5800261b) (by decide +kernel)
private theorem model3 : Realizes 183 4063 :=
  works_sound (board := 0x200401009802000401328010680004002000c5800321b) (by decide +kernel)
private theorem model4 : Realizes 183 4094 :=
  works_sound (board := 0x6100080400028100026020009030004042000c5800361a) (by decide +kernel)
private theorem model5 : Realizes 183 6143 :=
  works_sound (board := 0x400040008016004020098004820001400200885800361b) (by decide +kernel)
private theorem model6 : Realizes 183 7103 :=
  works_sound (board := 0x1810004300240006848000a10004002008d1800261b) (by decide +kernel)
private theorem model7 : Realizes 183 7135 :=
  works_sound (board := 0x6000240401008900042028000412005002008c1800321b) (by decide +kernel)
private theorem model8 : Realizes 183 7166 :=
  works_sound (board := 0x81000804200c04003008200302004002008c1800361a) (by decide +kernel)
private theorem model9 : Realizes 183 7679 :=
  works_sound (board := 0x8000d000090060400d008002804010008c4800361b) (by decide +kernel)
private theorem model10 : Realizes 183 7935 :=
  works_sound (board := 0x806000200940800410108012004002008c5000361b) (by decide +kernel)
private theorem model11 : Realizes 183 7999 :=
  works_sound (board := 0x81080020014000640800881000400200845880061b) (by decide +kernel)
private theorem model12 : Realizes 183 8031 :=
  works_sound (board := 0x40022d0000811000420005003008000408c5800121b) (by decide +kernel)
private theorem model13 : Realizes 183 8095 :=
  works_sound (board := 0x4200c080010000805a0044003008000408c5800221b) (by decide +kernel)
private theorem model14 : Realizes 183 8158 :=
  works_sound (board := 0x6000240401008900042028000412005002008c5800321a) (by decide +kernel)
private theorem model15 : Realizes 183 8175 :=
  works_sound (board := 0x84010000b10020681100100280004002008c5800341b) (by decide +kernel)
private theorem model16 : Realizes 183 8183 :=
  works_sound (board := 0x4400080300021601900100280004002008c5800360b) (by decide +kernel)
private theorem model17 : Realizes 183 8187 :=
  works_sound (board := 0x1810820200140006410008812004002008c58003613) (by decide +kernel)
private theorem model18 : Realizes 183 8189 :=
  works_sound (board := 0x1012802200948000510208012004002008c58003619) (by decide +kernel)
private theorem possible (p : Nat × Nat) (hp : p ∈ models) : Realizes 183 p.1 := by
  simp only [models,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact model0
  · exact model1
  · exact model2
  · exact model3
  · exact model4
  · exact model5
  · exact model6
  · exact model7
  · exact model8
  · exact model9
  · exact model10
  · exact model11
  · exact model12
  · exact model13
  · exact model14
  · exact model15
  · exact model16
  · exact model17
  · exact model18

private theorem allCovered : (List.range 8192).all covered = true := by decide +kernel

theorem spectrum (m : Nat) (hm : m < 8192) : Realizes 183 m ↔ forbidden m = false := by
  constructor
  · intro yes
    apply Bool.eq_false_iff.mpr
    intro no
    obtain ⟨k,hk,submask⟩ := List.any_eq_true.mp no
    exact impossible k hk (weaken submask yes)
  · intro h
    have facts := List.all_eq_true.mp allCovered m (List.mem_range.mpr hm)
    have via : models.any (fun p => sub m p.1) = true := by simpa [covered,h] using facts
    obtain ⟨p,hp,submask⟩ := List.any_eq_true.mp via
    exact weaken submask (possible p hp)

theorem ten_exclusions : ((List.range 8192).filter forbidden).length = 10 := by decide +kernel
theorem sharp : Realizes 182 8191 ∧ ¬ Realizes 183 8191 := by
  constructor
  · exact works_sound (board := 0x401200200d80005208008012004002008c5800361b) (by decide +kernel)
  · intro yes
    have hk := (spectrum 8191 (by decide)).mp yes
    exact (by decide : forbidden 8191 ≠ false) hk

end W117Catalogue183
#print axioms W117Catalogue183.spectrum
#print axioms W117Catalogue183.ten_exclusions
#print axioms W117Catalogue183.sharp
