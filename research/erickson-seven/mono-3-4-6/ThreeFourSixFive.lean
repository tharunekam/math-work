import ThreeFourSixTail
import SevenFiniteCore

namespace EricksonFamily.ThreeFourSix
open EricksonSevenFinite (Template Fits checked)

def complements : List Nat := [29,31,48,92,121]

private theorem case29 : ∃ w : Template, Fits w 29 16 :=
  checked (w:=⟨8,2,0,⟨1,2,1,2,0,0,2,0,0⟩⟩) (c:=29) (mask:=0x10000) (by decide +kernel) 16 (by decide +kernel)

private theorem case31 : ∃ w : Template, Fits w 31 16 :=
  checked (w:=⟨7,1,0,⟨2,1,0,1,0,0,2,0,0⟩⟩) (c:=31) (mask:=0x10000) (by decide +kernel) 16 (by decide +kernel)

private theorem case48 : ∃ w : Template, Fits w 48 16 :=
  checked (w:=⟨9,1,0,⟨2,1,0,1,0,0,2,0,0⟩⟩) (c:=48) (mask:=0x10000) (by decide +kernel) 16 (by decide +kernel)

private theorem case92 : ∃ w : Template, Fits w 92 16 :=
  checked (w:=⟨9,8,0,⟨1,2,1,2,0,0,2,0,0⟩⟩) (c:=92) (mask:=0x10000) (by decide +kernel) 16 (by decide +kernel)

private theorem case121 : ∃ w : Template, Fits w 121 16 :=
  checked (w:=⟨14,4,1,⟨2,1,2,2,0,0,0,2,2⟩⟩) (c:=121) (mask:=0x10000) (by decide +kernel) 16 (by decide +kernel)

theorem five {c : Nat} (hc : c∈complements) : ∃ w : Template, Fits w c 16 := by
  simp only [complements,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact case29
  · exact case31
  · exact case48
  · exact case92
  · exact case121

theorem full_order {n k : Nat} (hn : Layout n k) (low : 15≤k) : 0<n ∧ n≤2*k := by
  obtain ⟨a,b,d,room,total⟩ := hn
  have positive : 0<n := by
    by_cases zero : n=0
    · subst n
      change _ = 0 at total
      omega
    · omega
  refine ⟨positive,?_⟩
  by_cases big : 7≤n
  · have mul := Nat.mul_le_mul_left n (show 6≤n-1 by omega)
    rw [Nat.mul_comm n 6] at mul
    have budget : 3*(2*a+3*b+8*d) ≤ 4*n := by omega
    unfold EricksonFamily.triangle at total
    omega
  · omega

/-- All c>16 admit either a homogeneous finite spectrum witness or a
two-marker 3/4/6-block layout whose every induced internal palette avoids 14. -/
theorem uniform16 {c : Nat} (large : 16<c) :
    (∃ w : Template, Fits w c 16) ∨
    ∃ n : Nat, 0<n ∧ n≤2*c ∧ Layout n (c-2) ∧ ∀ q : Nat, ¬Layout q 14 := by
  by_cases blocked : c-2 ∈ bad
  · apply Or.inl
    apply five
    simp only [bad,List.mem_cons,List.not_mem_nil,or_false] at blocked
    simp only [complements,List.mem_cons,List.not_mem_nil,or_false]
    omega
  · obtain ⟨n,hn⟩ := (classification (c-2)).mpr blocked
    obtain ⟨pos,room⟩ := full_order hn (by omega)
    exact Or.inr ⟨n,pos,by omega,hn,fun q h => missing14 ⟨q,h⟩⟩

#print axioms five
#print axioms uniform16
end EricksonFamily.ThreeFourSix
