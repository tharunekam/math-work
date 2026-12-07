import StarRaw
import StarBits
namespace E19Star.Raw

set_option maxRecDepth 200000
set_option maxHeartbeats 0

private theorem tripleList : (List.range 165).map xyz = E19Enum.triples := by decide +kernel

private theorem pointBounds : (List.range 165).all (fun i =>
    let t := xyz i
    decide (t.1 < 11 ∧ t.2.1 < 11 ∧ t.2.2 < 11)) = true := by decide +kernel

theorem xyz_link {i : Nat} (hi : i < 165) : xyz i = E19Enum.fastDecode i ∧
    (xyz i).1 < 11 ∧ (xyz i).2.1 < 11 ∧ (xyz i).2.2 < 11 := by
  refine ⟨?_, of_decide_eq_true (List.all_eq_true.mp pointBounds i (List.mem_range.mpr hi))⟩
  rw [E19Enum.fastDecode_eq,E19Enum.decode,← tripleList]
  simp [hi]

private theorem armsCheck : (List.range 45).all (fun i =>
    decide (arm i = ((edge i).1,(edge i).2,starId i))) = true := by
  set_option maxRecDepth 200000 in
  set_option maxHeartbeats 0 in decide +kernel

theorem arm_link {i : Nat} (hi : i < 45) :
    arm i = ((edge i).1,(edge i).2,starId i) :=
  of_decide_eq_true (List.all_eq_true.mp armsCheck i (List.mem_range.mpr hi))

end E19Star.Raw
