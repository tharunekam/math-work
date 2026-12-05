import Unique45Composition
import Unique45Step00
import Unique45Step01
import Unique45Step02
import Unique45Step03
import Unique45Step04
import Unique45Step05
import Unique45Step06
import Unique45Step07
import Unique45Step08
import Unique45Step09
import Unique45Step10
import Unique45Step11
import Unique45Step12
import Unique45Step13
import Unique45Step14
import Unique45Step15
import Unique45Step16
import Unique45Step17
import Unique45Step18
import Unique45Step19
import Unique45Step20
import Unique45Step21

namespace Erdos142Interval90.UniquePacking

open FourTermInterval FourTermInterval.Extrema FourTermInterval.Packing

private theorem end_checked : checkTrail 45 22 22 1 689079 .done
    [39, 17, 35, 31, 19, 15, 11, 9, 5, 3, 1, 0, 4, 12, 16, 20, 22, 30, 32, 34, 38, 40, 44] [43, 41, 33, 7, 37, 29, 21, 13, 23, 27, 25, 2, 6, 8, 10, 14, 18, 24, 26, 28, 36, 42] = true := by decide +kernel

theorem unique_45_case {s : Nat → Bool} (free : Free s 45)
    (fixed : mask (fun j => s (2*j)) 0 23 = 5999941)
    (size : count (fun j => s (2*j+1)) 0 22 = 11) :
    mask (fun j => s (2*j+1)) 0 22 = 689079 := by
  have ev := (same_totals (f := fun j => s (2*j)) (g := (5999941 : Nat).testBit)
    0 23 (fun j _ hj => even_bit fixed (by omega))).1
  have twelve : count (5999941 : Nat).testBit 0 23 = 12 := by decide +kernel
  have large : 22 < count s 0 45 := by rw [count_45, ev, twelve, size]; decide
  have h0 : Known s 45 [0, 4, 12, 16, 20, 22, 30, 32, 34, 38, 40, 44] [2, 6, 8, 10, 14, 18, 24, 26, 28, 36, 42] := by
    exact ⟨fun x hx => (even_facts fixed true x hx).2, fun x hx => even_facts fixed false x hx⟩
  have h1 := force_off (x := 25) free large h0 (by decide) reject25 checked25
  have h2 := force_off (x := 27) free large h1 (by decide) reject27 checked27
  have h3 := force_off (x := 23) free large h2 (by decide) reject23 checked23
  have h4 := force_off (x := 13) free large h3 (by decide) reject13 checked13
  have h5 := force_off (x := 21) free large h4 (by decide) reject21 checked21
  have h6 := force_off (x := 29) free large h5 (by decide) reject29 checked29
  have h7 := force_off (x := 37) free large h6 (by decide) reject37 checked37
  have h8 := force_off (x := 7) free large h7 (by decide) reject7 checked7
  have h9 := force_on (x := 1) free large h8 (by decide) reject1 checked1
  have h10 := force_on (x := 3) free large h9 (by decide) reject3 checked3
  have h11 := force_on (x := 5) free large h10 (by decide) reject5 checked5
  have h12 := force_on (x := 9) free large h11 (by decide) reject9 checked9
  have h13 := force_on (x := 11) free large h12 (by decide) reject11 checked11
  have h14 := force_off (x := 33) free large h13 (by decide) reject33 checked33
  have h15 := force_on (x := 15) free large h14 (by decide) reject15 checked15
  have h16 := force_on (x := 19) free large h15 (by decide) reject19 checked19
  have h17 := force_on (x := 31) free large h16 (by decide) reject31 checked31
  have h18 := force_on (x := 35) free large h17 (by decide) reject35 checked35
  have h19 := force_off (x := 41) free large h18 (by decide) reject41 checked41
  have h20 := force_on (x := 17) free large h19 (by decide) reject17 checked17
  have h21 := force_off (x := 43) free large h20 (by decide) reject43 checked43
  have h22 := force_on (x := 39) free large h21 (by decide) reject39 checked39
  have agree := trail_sound free large .done _ _ h22.on h22.off end_checked
  have odd := (same_totals (f := fun j => s (2*j+1)) (g := (689079 : Nat).testBit)
    0 22 (fun j _ hj => agree j (by omega))).2
  exact odd.trans (by decide +kernel)

#print axioms unique_45_case

end Erdos142Interval90.UniquePacking
