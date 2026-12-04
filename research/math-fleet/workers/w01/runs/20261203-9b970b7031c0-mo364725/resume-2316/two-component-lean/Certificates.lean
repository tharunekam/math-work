import Masks0
import Masks1
import Masks2
import Masks3
import Masks4
import Masks5
import Masks6
import Masks7
import Rows0
import Rows1
import Rows2
import Rows3
namespace W01MO364725.TwoComponent
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem all_blocks (q r : Fin 64) : maskCheck (q.val * 64 + r.val) = true := by
  fin_cases q
  · exact masks0 r
  · exact masks1 r
  · exact masks2 r
  · exact masks3 r
  · exact masks4 r
  · exact masks5 r
  · exact masks6 r
  · exact masks7 r
  · exact masks8 r
  · exact masks9 r
  · exact masks10 r
  · exact masks11 r
  · exact masks12 r
  · exact masks13 r
  · exact masks14 r
  · exact masks15 r
  · exact masks16 r
  · exact masks17 r
  · exact masks18 r
  · exact masks19 r
  · exact masks20 r
  · exact masks21 r
  · exact masks22 r
  · exact masks23 r
  · exact masks24 r
  · exact masks25 r
  · exact masks26 r
  · exact masks27 r
  · exact masks28 r
  · exact masks29 r
  · exact masks30 r
  · exact masks31 r
  · exact masks32 r
  · exact masks33 r
  · exact masks34 r
  · exact masks35 r
  · exact masks36 r
  · exact masks37 r
  · exact masks38 r
  · exact masks39 r
  · exact masks40 r
  · exact masks41 r
  · exact masks42 r
  · exact masks43 r
  · exact masks44 r
  · exact masks45 r
  · exact masks46 r
  · exact masks47 r
  · exact masks48 r
  · exact masks49 r
  · exact masks50 r
  · exact masks51 r
  · exact masks52 r
  · exact masks53 r
  · exact masks54 r
  · exact masks55 r
  · exact masks56 r
  · exact masks57 r
  · exact masks58 r
  · exact masks59 r
  · exact masks60 r
  · exact masks61 r
  · exact masks62 r
  · exact masks63 r

theorem all_maskChecks (m : Nat) (hm : m < 4096) : maskCheck m = true := by
  let q : Fin 64 := ⟨m / 64, by omega⟩
  let r : Fin 64 := ⟨m % 64, by omega⟩
  have he : m = q.val * 64 + r.val := by dsimp [q,r]; omega
  rw [he]
  exact all_blocks q r

theorem all_masks (m : Nat) (hm : m < 4096) : maskOK m = true := by
  have h := all_maskChecks m hm
  simp only [maskCheck, Bool.and_eq_true, beq_iff_eq] at h
  simpa only [maskOK, h.1] using h.2

theorem all_rows (i : Fin 58) : badRow i = true := by
  fin_cases i
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9
  · exact row10
  · exact row11
  · exact row12
  · exact row13
  · exact row14
  · exact row15
  · exact row16
  · exact row17
  · exact row18
  · exact row19
  · exact row20
  · exact row21
  · exact row22
  · exact row23
  · exact row24
  · exact row25
  · exact row26
  · exact row27
  · exact row28
  · exact row29
  · exact row30
  · exact row31
  · exact row32
  · exact row33
  · exact row34
  · exact row35
  · exact row36
  · exact row37
  · exact row38
  · exact row39
  · exact row40
  · exact row41
  · exact row42
  · exact row43
  · exact row44
  · exact row45
  · exact row46
  · exact row47
  · exact row48
  · exact row49
  · exact row50
  · exact row51
  · exact row52
  · exact row53
  · exact row54
  · exact row55
  · exact row56
  · exact row57

theorem all_patterns_bad (i : Nat) (hi : i < weights.size) (t : List Int) (ht : t ∈ patterns.toList) :
    badOK i t = true := by
  have hn : weights.size = 58 := by decide
  exact List.all_eq_true.mp (all_rows ⟨i, hn ▸ hi⟩) _ ht

theorem candidate_count : ((List.range 4096).filter candidate).length = 333 := by
  have hf : (List.range 4096).filter candidate = (List.range 4096).filter (expected.testBit ·) := by
    apply List.filter_congr
    intro m hm
    exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp (all_maskChecks m (List.mem_range.mp hm))).1
  rw [hf]
  decide +kernel

#print axioms all_maskChecks
#print axioms all_masks
#print axioms all_rows
#print axioms all_patterns_bad
#print axioms candidate_count

end W01MO364725.TwoComponent
