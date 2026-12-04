import W19SmallTableLookup
namespace W19FiveCutIndex
open W19PhysicalRecordTable W19SmallTableLookup W19ExactWord

def test (es : List Raw) (l r : Table) : Bool :=
  match es[(key l r)%243]? with
  | none => false
  | some e => e.1 == digits l && e.2.1 == digits r

theorem hit {es : List Raw} {l r : Table} (h : test es l r=true) :
    ∃ e∈es,e.1=digits l ∧ e.2.1=digits r := by
  cases eq : es[(key l r)%243]? with
  | none => simp [test,eq] at h
  | some e => exact ⟨e,List.mem_of_getElem? eq,by simpa [test,eq] using h⟩
end W19FiveCutIndex
