import Copy10
import Copy12
import Copy27
import Copy33
import Copy45
import Copy49
import Copy53
import Copy57
import Copy60
import Copy63
import Copy114
import Copy170
import Copy174
import Copy194
import Copy203
import Copy207
import Copy208
import Copy339
import Copy504
import Copy525
import Copy543
import Copy567
import Copy568
import Copy569
import Copy579
import Copy825
import Copy890
import Copy894
import Copy905
import Copy921
import Copy928
import Copy954
import Copy984
namespace E107Copy91

theorem allChecked (i : Nat) (hi : i ∈ [10,12,27,33,45,49,53,57,60,63,114,170,174,194,203,207,208,339,504,525,543,567,568,569,579,825,890,894,905,921,928,954,984]) : Refuted i := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fallback10
  · exact fallback12
  · exact fallback27
  · exact fallback33
  · exact fallback45
  · exact fallback49
  · exact fallback53
  · exact fallback57
  · exact fallback60
  · exact fallback63
  · exact fallback114
  · exact fallback170
  · exact fallback174
  · exact fallback194
  · exact fallback203
  · exact fallback207
  · exact fallback208
  · exact fallback339
  · exact fallback504
  · exact fallback525
  · exact fallback543
  · exact fallback567
  · exact fallback568
  · exact fallback569
  · exact fallback579
  · exact fallback825
  · exact fallback890
  · exact fallback894
  · exact fallback905
  · exact fallback921
  · exact fallback928
  · exact fallback954
  · exact fallback984
#print axioms allChecked
end E107Copy91
