import FirstZeroRaw
import DirectPhysical

/-! Local witnesses for every geometric, counter, interval, and boundary clause in the sparse 139-cell problem. -/
namespace Green17FirstZero.LocalReason

inductive Index where
  | geometry (m : Nat) (pol : Bool) (d a : Nat)
  | transition (i k which : Nat)
  | window (s w k b : Nat)
  | context (which : Nat)

def clause (second : Nat) : Index → Clause
  | .geometry m pol d a => (List.range (m+1)).map fun j => (.cell (a+j*(d+1)),pol)
  | .transition i k which => ((Green17FirstZero.transition (i+1) (k+1))[which]?).getD []
  | .window s w k b => Green17FirstZero.window s w k b
  | .context which => ((Green17FirstZero.context second)[which]?).getD []

def Valid (second : Nat) : Index → Prop
  | .geometry m pol d a => ((m=2 ∧ pol=false) ∨ (m=16 ∧ pol=true)) ∧ d<138/m ∧ a<139-m*(d+1)
  | .transition i k which => i<139 ∧ k<13 ∧ which<(Green17FirstZero.transition (i+1) (k+1)).length
  | .window s w k b => (w,b)∈widths ∧ s<140-w ∧ k<13
  | .context which => which<(Green17FirstZero.context second).length

instance (second : Nat) (tag : Index) : Decidable (Valid second tag) := by
  cases tag <;> unfold Valid <;> infer_instance

private theorem nth_mem (xs : List Clause) (i : Nat) (h : i<xs.length) : xs[i]?.getD [] ∈xs := by
  simpa [h] using (List.getElem_mem h : xs[i]∈xs)

theorem member (second : Nat) (tag : Index) (valid : Valid second tag) :
    clause second tag∈symbolic second true := by
  simp [symbolic,or_assoc]
  cases tag with
  | geometry m pol d a =>
    obtain ⟨kind,dp,room⟩:=valid
    have inside : clause second (.geometry m pol d a) ∈ geometry m pol :=
      List.mem_flatMap.mpr ⟨d,List.mem_range.mpr dp,List.mem_map.mpr ⟨a,List.mem_range.mpr room,rfl⟩⟩
    rcases kind with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Or.inl inside
    · exact Or.inr (Or.inl inside)
  | transition i k t =>
    obtain ⟨ib,kb,tb⟩:=valid
    exact Or.inr (Or.inr (Or.inl (List.mem_flatMap.mpr ⟨i,List.mem_range.mpr ib,
      List.mem_flatMap.mpr ⟨k,List.mem_range.mpr kb,nth_mem _ t tb⟩⟩)))
  | window s w k b =>
    obtain ⟨level,sb,kb⟩:=valid
    exact Or.inr (Or.inr (Or.inr (Or.inl (List.mem_flatMap.mpr ⟨(w,b),level,
      List.mem_flatMap.mpr ⟨s,List.mem_range.mpr sb,List.mem_map.mpr ⟨k,List.mem_range.mpr kb,rfl⟩⟩⟩))))
  | context t => exact Or.inr (Or.inr (Or.inr (Or.inr (nth_mem _ _ valid))))

theorem reason (second : Nat) (tag : Index) (valid : Valid second tag) (target : Green17Direct.Row)
    (kept : keep (encode (clause second tag))=true)
    (fits : (encode (clause second tag)).all (fun l=>target.contains l)=true)
    (v : Nat → Bool) (model : (source second true).eval v=true) : Green17Direct.Blocked v target := by
  have mem : encode (clause second tag) ∈ (source second true).clauses := by
    change _∈(((symbolic second true).map encode).filter keep).toArray
    have there : encode (clause second tag)∈((symbolic second true).map encode).filter keep :=
      List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_,member second tag valid,rfl⟩,kept⟩
    simpa using there
  have yes := Array.all_eq_true_iff_forall_mem.mp model _ mem
  obtain ⟨lit,inside,bit⟩:=List.any_eq_true.mp yes
  have ok:=List.all_eq_true.mp fits lit inside
  apply Green17Direct.blocked_of_eval
  exact List.any_eq_true.mpr ⟨lit,by simpa using ok,bit⟩

#print axioms reason
end Green17FirstZero.LocalReason
