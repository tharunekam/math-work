import TwinBlock0
import TwinBlock1
import TwinBlock2
import TwinBlock3
import TwinBlock4
import TwinBlock5
import TwinBlock6
import TwinBlock7
import TwinBlock8
import TwinBlock9
import TwinBlock10
import TwinBlock11
import TwinBlock12
 
namespace Cage70.TwinSearch
open Erdos64Cage35 Cage70.Geometry Cage70.Geometry.RootDistance Cage70.PerfectStrip
open Cage70.Strip.Search Finset

theorem prepend {u : ℕ × ℕ} {us : List (ℕ × ℕ)} (h : closed u)
    (rest : ∀ p ∈ us, closed p) : ∀ p ∈ u::us, closed p := by
  intro p mem
  rcases List.mem_cons.mp mem with eq | tail
  · exact eq.symm ▸ h
  · exact rest p tail

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem exhaustive : ∀ p ∈ starts, closed p :=
  prepend start0 (prepend start1 (prepend start2 (prepend start3 (
  prepend start4 (prepend start5 (prepend start6 (prepend start7 (
  prepend start8 (prepend start9 (prepend start10 (prepend start11 (
  prepend start12 (prepend start13 (prepend start14 (prepend start15 (
  prepend start16 (prepend start17 (prepend start18 (prepend start19 (
  prepend start20 (prepend start21 (prepend start22 (prepend start23 (
  prepend start24 (prepend start25 (prepend start26 (prepend start27 (
  prepend start28 (prepend start29 (prepend start30 (prepend start31 (
  prepend start32 (prepend start33 (prepend start34 (prepend start35 (
  prepend start36 (prepend start37 (prepend start38 (prepend start39 (
  prepend start40 (prepend start41 (prepend start42 (prepend start43 (
  prepend start44 (prepend start45 (prepend start46 (prepend start47 (
  prepend start48 (prepend start49 (prepend start50 (prepend start51 (
  prepend start52 (prepend start53 (prepend start54 (prepend start55 (
  prepend start56 (prepend start57 (prepend start58 (prepend start59 (
  prepend start60 (prepend start61 (prepend start62 (prepend start63 (
  prepend start64 (prepend start65 (prepend start66 (prepend start67 (
  prepend start68 (prepend start69 (prepend start70 (prepend start71 (
  prepend start72 (prepend start73 (prepend start74 (prepend start75 (
  prepend start76 (prepend start77 (prepend start78 (prepend start79 (
  prepend start80 (prepend start81 (prepend start82 (prepend start83 (
  prepend start84 (prepend start85 (prepend start86 (prepend start87 (
  prepend start88 (prepend start89 (prepend start90 (prepend start91 (
  prepend start92 (prepend start93 (prepend start94 (prepend start95 (
  prepend start96 (prepend start97 (prepend start98 (prepend start99 (
  prepend start100 (prepend start101 (prepend start102 (prepend start103 (
  prepend start104 (prepend start105 (prepend start106 (prepend start107 (
  prepend start108 (prepend start109 (prepend start110 (prepend start111 (
  prepend start112 (prepend start113 (prepend start114 (prepend start115 (
  prepend start116 (prepend start117 (prepend start118 (prepend start119 (
  prepend start120 (prepend start121 (prepend start122 (prepend start123 (
  prepend start124 (prepend start125 (prepend start126 (prepend start127 (
  prepend start128 (prepend start129 (prepend start130 (prepend start131 (
  prepend start132 (prepend start133 (prepend start134 (prepend start135 (
  prepend start136 (prepend start137 (prepend start138 (prepend start139 (
  prepend start140 (prepend start141 (prepend start142 (prepend start143 (
  prepend start144 (prepend start145 (prepend start146 (prepend start147 (
  prepend start148 (prepend start149 (prepend start150 (prepend start151 (
  prepend start152 (prepend start153 (prepend start154 (prepend start155 (
  prepend start156 (prepend start157 (prepend start158 (prepend start159 (
  prepend start160 (prepend start161 (prepend start162 (prepend start163 (
  prepend start164 (prepend start165 (prepend start166 (prepend start167 (
  prepend start168 (prepend start169 (prepend start170 (prepend start171 (
  prepend start172 (prepend start173 (show ∀ p ∈ ([] : List (ℕ × ℕ)), closed p from by simp))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem replay {R : Inc} (h : ValidInc 35 R) {g : Table} (sym : SymmI g)
    (sub : Admissible g (fun s x y => side R s x y = true))
    (member : (g.pt,g.ln) ∈ starts)
    (noClique : ∀ s, ¬ ∃ S : Finset V, S.card = 5 ∧
      ∀ i ∈ S, ∀ j ∈ S, i ≠ j → distant (side R s) i j) : False :=
  exhaustive _ member R ⟨h,noClique,sub,sym,empty_ok _⟩

end Cage70.TwinSearch
#print axioms Cage70.TwinSearch.exhaustive
#print axioms Cage70.TwinSearch.replay
