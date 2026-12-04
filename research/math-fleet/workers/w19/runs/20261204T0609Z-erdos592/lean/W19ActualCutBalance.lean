/- SPDX-License-Identifier: Apache-2.0
The cut-balance identity and its six-case proof originate with @aliuyar1234
in the accepted Erdős 591 proof, upstream commit
618a8ba165fb9d0097808c5bf546444d1790f289. Here they are applied to the
actual height-three trace and its physical record tables.
-/
import W19ActualTraceCover
import W19PhysicalRecordTable
import W19TableEnumeration
namespace W19ActualCutBalance
open W19MarkedCuts W19WeaveTokens W19ShapeCodec W19ActualTraceCover W19PhysicalRecordTable

theorem balance {active side : Bool} {l r s : List Event} (w : Weave active l r s side) :
    l.count .cut + (!active).toNat = r.count .cut + side.toNat := by
  induction w with
  | finishLeft h | finishRight h => simp [List.count_eq_zero_of_not_mem h]
  | leftMove h _ ih | rightMove h _ ih => simpa [List.count_cons,h] using ih
  | leftCut _ ih | rightCut _ ih => simp_all [Bool.toNat] <;> omega

theorem rootBalance {floor : ℕ} (t : Trace floor) :
    t.leftEvents.count .cut=t.rightEvents.count .cut+t.side.toNat := balance t.woven

theorem inside {floor : ℕ} (t : Trace floor) (h : t.side=true) :
    t.leftEvents.count .cut=t.rightEvents.count .cut+1 := by
  simpa only [h,Bool.toNat_true] using rootBalance t

theorem outside {floor : ℕ} (t : Trace floor) (h : t.side=false) :
    t.leftEvents.count .cut=t.rightEvents.count .cut := by
  simpa only [h,Bool.toNat_false,Nat.add_zero] using rootBalance t

/-- Both digit tables are genuine physical records and have the exact counts
selected by the chronological return direction of this single trace. -/
theorem recordedTables {floor : ℕ} (t : Trace floor) :
    ∃ x ∈ W19TableEnumeration.tables (t.leftEvents.count .cut),
      ∃ y ∈ W19TableEnumeration.tables (t.rightEvents.count .cut),
        t.leftEvents.filterMap countEvent=digits x ∧ t.rightEvents.filterMap countEvent=digits y := by
  have zs : (0::t.allEvents.filterMap Event.number).Pairwise (·<·) :=
    List.pairwise_cons.mpr ⟨fun a ha => (Nat.zero_le floor).trans_lt ((List.pairwise_cons.mp t.sorted).1 a ha),
      (List.pairwise_cons.mp t.sorted).2⟩
  obtain ⟨ll,rr⟩ := t.woven.localNumbers
  obtain ⟨x,xgood,xcode,xcuts⟩ := actual t.leftRead (zs.sublist (ll.cons_cons 0))
  obtain ⟨y,ygood,ycode,ycuts⟩ := actual t.rightRead (zs.sublist (rr.cons_cons 0))
  exact ⟨x,xcuts ▸ W19TableEnumeration.complete xgood,y,ycuts ▸ W19TableEnumeration.complete ygood,xcode,ycode⟩

theorem insideZero {floor : ℕ} (t : Trace floor) (h : t.side=true) (hz : t.rightEvents.count .cut=0) :
    t.leftEvents.filterMap countEvent=[1,0,0] ∧ t.rightEvents.filterMap countEvent=[0] := by
  have hl := inside t h
  rw [hz] at hl
  obtain ⟨x,hx,y,hy,ex,ey⟩ := recordedTables t
  rw [hl] at hx
  rw [hz] at hy
  change x∈[[[1]]] at hx
  change y∈[[]] at hy
  obtain rfl := List.mem_singleton.mp hx
  obtain rfl := List.mem_singleton.mp hy
  exact ⟨ex,ey⟩

end W19ActualCutBalance
