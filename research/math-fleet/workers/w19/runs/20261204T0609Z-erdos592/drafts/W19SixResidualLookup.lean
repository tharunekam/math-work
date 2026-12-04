/- SPDX-License-Identifier: Apache-2.0
Every successful compact six/five residual lookup has an actual
kernel-checked physical word with precisely the two requested records.
-/
import W19SixResidualWords0
import W19SixResidualWords1
import W19SixResidualWords2
namespace W19SixResidualLookup
open W19SmallTableLookup W19PhysicalRecordTable W19ExactWord W19CertifiedCover
private def words : ℕ → List Raw
  | 0 => W19SixResidualWords0.entries
  | 1 => W19SixResidualWords1.entries
  | 2 => W19SixResidualWords2.entries
  | _ => []
private theorem valid : ∀ n,(words n).all (fun e => accepts e.1 e.2.1 e.2.2)=true
  | 0 => W19SixResidualWords0.checked
  | 1 => W19SixResidualWords1.checked
  | 2 => W19SixResidualWords2.checked
  | _+3 => rfl
private theorem records : ∀ n,(words n).map (fun e => (e.1,e.2.1))=W19SixResidualData.batch n
  | 0 => W19SixResidualWords0.records
  | 1 => W19SixResidualWords1.records
  | 2 => W19SixResidualWords2.records
  | _+3 => rfl

theorem found {l r : Table} (h : W19SixResidualData.matches l r=true) :
    ∃ e : Entry,Checks e=true ∧ e.leftRecord=digits l ∧ e.rightRecord=digits r := by
  let i := W19SixResidualData.address l r
  have hit : (W19SixResidualData.batch (i/243))[i%243]?=some (digits l,digits r) := of_decide_eq_true h
  have mem := List.mem_of_getElem? hit
  rw [←records] at mem
  obtain ⟨q,hq,eq⟩ := List.mem_map.mp mem
  exact ⟨liftEntry q,List.all_eq_true.mp (valid _) q hq,congrArg Prod.fst eq,congrArg Prod.snd eq⟩
end W19SixResidualLookup
