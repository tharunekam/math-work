module
prelude
public import SingleGapSixLift
public import SharpRationalCarry

@[expose] public section
namespace Erdos41.SharpFloorB3Witness
open SharpRoundedSums SingleGapSixTags SingleGapSixLift

private theorem support_three {P : Nat → Prop} (a b c : Nat) (ha : P a) (hb : P b) (hc : P c) :
    ∀x∈[a,b,c],P x := by
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl <;> assumption

/-- Every reduced rational slope failing the sharp criterion has a genuine
six-site B3 counterexample to floor-affine preservation, for every residue
rotation of the intercept. -/
theorem witness (p q b u v : Nat) (qpos : 0<q) (ppos : 0<p)
    (unit : p*u=q*v+1) (small : p≤3*(q-1)) :
    ∃a : Fin 6 → Nat,ListTripleBridge.Unique (fun x => ∃i,a i=x) ∧
      ¬ListTripleBridge.Unique (fun x => ∃i,image p q b (a i)=x) := by
  obtain ⟨xs,ys,lx,ly,old,rounded⟩ := SharpRationalCarry.witness p q b 3 u v qpos
    (by decide) unit small
  obtain ⟨x,y,z,rfl⟩ := split3 xs lx
  obtain ⟨n,m,w,rfl⟩ := split3 ys ly
  let low := fun i : Fin 6 => [x,y,n,m,z,w][i.val]'(by exact i.isLt)
  let U := x+y+n+m+z+w
  let K := 3*U+p*U+b+2
  let T := q*K
  let a := site T low
  have ku : 3*U<K := by dsimp only [K]; omega
  have kt : K≤T := by simpa only [T,Nat.one_mul] using Nat.mul_le_mul_right K qpos
  have room : 3*U<T := by omega
  have inside (i : Fin 6) : low i≤U := by
    have mem : low i∈[x,y,n,m,z,w] := List.getElem_mem _
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    dsimp only [U]
    rcases mem with e|e|e|e|e|e <;> omega
  have delta : (positive.map low).sum≠(negative.map low).sum := by
    change x+(y+(z+0))≠n+(m+(w+0))
    simp only [List.sum_cons,List.sum_nil] at old
    omega
  refine ⟨a,unique T U low room inside delta,?_⟩
  let f := fun i => image p q b (a i)
  have digits (i : Fin 6) : f i=p*K*code i+image p q b (low i) := by
    change (p*((q*K)*code i+low i)+b)/q=_
    have align : p*((q*K)*code i+low i)+b=q*(p*K*code i)+(p*low i+b) := by grind
    rw [align,Nat.mul_add_div qpos]
    rfl
  have same : ([f 0,f 1,f 4] : List Nat).sum=[f 2,f 3,f 5].sum := by
    simp only [List.sum_cons,List.sum_nil,Nat.add_zero,digits]
    change p*K*1+image p q b x+(p*K*7+image p q b y+(p*K*2401+image p q b z))=
      p*K*49+image p q b n+(p*K*343+image p q b m+(p*K*2017+image p q b w))
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at rounded
    omega
  have headBound : image p q b x<p*K := by
    have le : image p q b x≤p*x+b := Nat.div_le_self _ _
    have xu : x≤U := by dsimp only [U]; omega
    have pu := Nat.mul_le_mul_left p xu
    have kb : K≤p*K := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right K ppos
    have beyond : p*U+b<K := by dsimp only [K]; omega
    omega
  intro uniq
  have haveSite (i : Fin 6) : ∃j,image p q b (a j)=f i := ⟨i,rfl⟩
  have perm := uniq [f 0,f 1,f 4] [f 2,f 3,f 5]
    (support_three _ _ _ (haveSite 0) (haveSite 1) (haveSite 4))
    (support_three _ _ _ (haveSite 2) (haveSite 3) (haveSite 5)) rfl rfl same
  have bad := perm.mem_iff.mp (show f 0∈[f 0,f 1,f 4] from .head _)
  simp only [List.mem_cons,List.not_mem_nil,or_false,digits] at bad
  change p*K*1+image p q b x=p*K*49+image p q b n ∨
    p*K*1+image p q b x=p*K*343+image p q b m ∨
    p*K*1+image p q b x=p*K*2017+image p q b w at bad
  omega

end Erdos41.SharpFloorB3Witness
#print axioms Erdos41.SharpFloorB3Witness.witness
