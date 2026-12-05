import W51ShieldPhysical

/-! An established ten-cell shield ends in a black cell. During the next
44 black ticks that cell drives the next block of ten. -/

namespace W51.ShieldIteration
open W51.ShieldRank W51.ShieldPhysical W51.SevenHistory

theorem blocks_of_certificate (rank : Nat → Nat) (check : ∀ w, w<2^18 → lawful rank w=true)
    (s : Nat → Int → Bool) (update : Evolves s) (A : Nat) (c : Int)
    (n t : Nat) (enough : 44*n≤t) (black : ∀ d, d<t → s (A+d) c=true)
    (i : Nat) (hi : i<10*n) : s (A+t) (c+((i+1 : Nat) : Int))=(682 : Nat).testBit (i%10) := by
  induction n generalizing t i with
  | zero => omega
  | succ n ih =>
    by_cases early : i<10*n
    · exact ih t (by omega) black i early
    let C := c+((10*n : Nat) : Int)
    have drive (r : Nat) (hr : r<44) : s (A+(t-44)+r) C=true := by
      rw [show A+(t-44)+r=A+(t-44+r) by omega]
      by_cases z : n=0
      · subst n
        simpa [C] using black (t-44+r) (by omega)
      · let j := 10*n-1
        have edge := ih (t-44+r) (by omega) (fun d hd => black d (by omega)) j (by dsimp [j]; omega)
        have idx : j%10=9 := by dsimp [j]; omega
        have loc : c+((j+1 : Nat) : Int)=C := by dsimp [j,C]; omega
        rw [idx,loc] at edge
        exact edge
    have new_ := ten_of_certificate rank check s update (A+(t-44)) C drive (i-10*n) (by omega)
    have time_ : A+(t-44)+44=A+t := by omega
    have loc : C+(((i-10*n+1 : Nat) : Int))=c+((i+1 : Nat) : Int) := by dsimp [C]; omega
    have mod_ : i-10*n=i%10 := by omega
    rw [time_,loc,mod_] at new_
    exact new_

#print axioms blocks_of_certificate
end W51.ShieldIteration
