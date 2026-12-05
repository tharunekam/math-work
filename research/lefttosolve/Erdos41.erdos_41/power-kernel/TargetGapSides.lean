module
prelude
public import TargetGapPaths
public import RationalPowerRelations

@[expose] public section
namespace Erdos41.TargetGapSides
open TargetGapCertificate TargetGapDominance TargetGapWalk TargetGapPaths

/-- Read one sign of the gap list as genuine exponents from the given top. -/
def side (F : Nat) (b : Bool) : List Step → List Nat
  | [] => []
  | u::us => if u.plus=b then (F-u.gap)::side F b us else side F b us

theorem side_mem (F : Nat) (b : Bool) (ts : List Step) (e : Nat) :
    e∈side F b ts ↔ ∃u∈ts,u.plus=b ∧ F-u.gap=e := by
  induction ts with
  | nil => simp [side]
  | cons u us ih =>
    by_cases hit : u.plus=b
    · simp only [side,if_pos hit,List.mem_cons,ih]
      constructor
      · rintro (same|⟨v,hv,color,val⟩)
        · exact ⟨u,Or.inl rfl,hit,same.symm⟩
        · exact ⟨v,Or.inr hv,color,val⟩
      · rintro ⟨v,(rfl|hv),color,val⟩
        · exact Or.inl val.symm
        · exact Or.inr ⟨v,hv,color,val⟩
    · simp only [side,if_neg hit,ih,List.mem_cons]
      constructor
      · rintro ⟨v,hv,color,val⟩
        exact ⟨v,Or.inr hv,color,val⟩
      · rintro ⟨v,(rfl|hv),color,val⟩
        · exact False.elim (hit color)
        · exact ⟨v,hv,color,val⟩

theorem side_count (F : Nat) (b : Bool) (ts : List Step) : (side F b ts).length=count b ts := by
  induction ts with
  | nil => rfl
  | cons u us ih =>
    by_cases hit : u.plus=b <;> simp [side,count,hit,ih,Nat.add_comm]

theorem count_total (ts : List Step) : count true ts+count false ts=ts.length := by
  induction ts with
  | nil => rfl
  | cons u us ih =>
    cases e : u.plus <;> simp only [count,e,List.length_cons,Bool.false_eq_true,
      Bool.true_eq_false,if_true,if_false,Nat.zero_add] <;> omega

theorem side_mass (F : Nat) (b : Bool) (ts : List Step) (cap : ∀u∈ts,u.gap≤F) :
    ((side F b ts).map (RationalPowerEndpoints.weight 3 2 F)).sum=mass F b ts := by
  induction ts with
  | nil => rfl
  | cons u us ih =>
    have here:=cap u (by simp)
    have rest:=ih (fun v hv => cap v (List.mem_cons_of_mem u hv))
    have exp : F-(F-u.gap)=u.gap := by omega
    by_cases hit : u.plus=b
    · simp only [side,if_pos hit,List.map_cons,List.sum_cons,rest,mass]
      simp only [RationalPowerEndpoints.weight,exp,weight,Nat.mul_comm]
    · simp only [side,mass,if_neg hit,Nat.zero_add,rest]

def raw (F : Nat) (ts : List Step) : Int := (mass F true ts:Int)-(mass F false ts:Int)

theorem root_total (k F : Nat) (ts : List Step) :
    total F ⟨k,0,1,1,0,true⟩ ts=raw F (⟨0,true⟩::ts) := by
  simp [raw,total,mass,weight]

/-- A nonempty exact zero in a gap sequence whose equal exponents have
the same sign consumes five or more atoms. A balanced exact zero requires
at least five atoms on each side. -/
theorem vanishing_budget (F : Nat) (ts : List Step) (ne : ts≠[])
    (cap : ∀u∈ts,u.gap≤F) (colors : SameGap ts) (zero : raw F ts=0) :
    5≤ts.length ∧ (count true ts=count false ts → 5≤count true ts) := by
  let xs:=side F true ts
  let ys:=side F false ts
  have nx : xs.length=count true ts := side_count .. 
  have ny : ys.length=count false ts := side_count ..
  have n:=count_total ts
  have both : xs++ys≠[] := by
    intro nil
    have len:=congrArg List.length nil
    simp only [List.length_append,List.length_nil] at len
    have pos:=List.length_pos_iff.mpr ne
    omega
  have up (b : Bool) (a : Nat) (ha : a∈side F b ts) : a≤F := by
    obtain ⟨u,_,_,rfl⟩:=(side_mem ..).mp ha
    exact Nat.sub_le .. 
  have dis (a : Nat) (ha : a∈xs) (hb : a∈ys) : False := by
    obtain ⟨u,hu,cu,vu⟩:=(side_mem F true ts a).mp ha
    obtain ⟨v,hv,cv,vv⟩:=(side_mem F false ts a).mp hb
    have uF:=cap u hu
    have vF:=cap v hv
    have equal:=colors u hu v hv (by omega)
    simp [cu,cv] at equal
  have same : (xs.map (RationalPowerEndpoints.weight 3 2 F)).sum=
      (ys.map (RationalPowerEndpoints.weight 3 2 F)).sum := by
    rw [show xs=side F true ts from rfl,show ys=side F false ts from rfl,
      side_mass F true ts cap,side_mass F false ts cap]
    simp only [raw] at zero
    omega
  have finite:=RationalPowerRelations.budget 3 2 F xs ys (by decide) (by decide) (by decide)
    both (fun e he => (List.mem_append.mp he).elim (up true e) (up false e)) dis same
  exact ⟨by omega,by intro h; have q:=finite.2 (by omega); omega⟩

end Erdos41.TargetGapSides
#print axioms Erdos41.TargetGapSides.side_mass
#print axioms Erdos41.TargetGapSides.root_total
#print axioms Erdos41.TargetGapSides.vanishing_budget
