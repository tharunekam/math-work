import ApexSystem
import ApexOrders
import MarkedWithinClass
import InfinityAmbient
import PrimePartialCoordinates
import TruncatedOrders

/-! Extend the regular graph to projective order. The marked coordinates
identify an edge removed in each consecutive class pair. -/
namespace Ramsey552.InfinityOrders
open EdgePentagons RegularOrders PrimeFiber ApexPorts

private abbrev Frame (p : Nat) := Sum (Vertex p p) (Fin p)

private def point {p : Nat} (odd : p%2=1) (s : Fin p) : Vertex p p :=
  (s,MarkedWithinClass.mark odd s)

private theorem wraps {p : Nat} (i : Fin p) :
    (p:Int)∣((successor i).val:Int)-i.val-1 := by
  unfold successor;split
  · exact ⟨0,by simp;omega⟩
  · refine ⟨-1,?_⟩;simp;have := i.isLt;omega

private theorem block_next {p : Nat} (odd : p%2=1) (i : Fin p) :
    Block (point odd i) (point odd (successor i)) :=
  MarkedWithinClass.adjacent odd i (successor i) (wraps i)

private theorem relabel {p k : Nat} (pos : 0<p) (H : Graph (Sum (Frame p) Unit))
    (reg : Degree H k) : ExistsAt k (p*p+p+1) := by
  let fw : Frame p → Fin (p*p+p) := fun x=>glue (Sum.map encode id x)
  let bw : Fin (p*p+p) → Frame p := fun z=>Sum.map (decode pos) id (split z)
  have first (x) : bw (fw x)=x := by cases x <;> simp [fw,bw,split_glue,Sum.map,decode_encode]
  have second (z) : fw (bw z)=z := by
    have h := glue_split (a:=p*p) (b:=p) z
    generalize eq : split (a:=p*p) (b:=p) z=u at h
    cases u <;> simp [fw,bw,eq,Sum.map,encode_decode] at h ⊢ <;> exact h
  let go : Sum (Frame p) Unit → Sum (Fin (p*p+p)) (Fin 1) := Sum.map fw (fun _=>0)
  let back : Sum (Fin (p*p+p)) (Fin 1) → Sum (Frame p) Unit := Sum.map bw (fun _=>())
  have a (x) : back (go x)=x := by
    cases x with
    | inl x => exact congrArg Sum.inl (first x)
    | inr x => cases x;rfl
  have b (z) : go (back z)=z := by
    cases z with
    | inl x => exact congrArg Sum.inl (second x)
    | inr x => exact congrArg Sum.inr (Fin.ext (by change 0=x.val;have := x.isLt;omega))
  exact sum_order _ (transport_degree reg go back a b)

private theorem first_stage {p k : Nat} (odd : p%2=1) (two : 2≤k) (even : k%2=0)
    (room : k<p) (prime : PrimeRuler.PrimeDivisor p) :
    ∃ G : Graph (Frame p), Degree G k ∧
      (∀x y,G.adj x y → ApexAmbient.Adj (fun i : Fin p=>i) x y) ∧
      (∀i,G.adj (.inr i) (.inl (point odd i))) ∧
      ∀i,¬G.adj (.inl (point odd i)) (.inl (point odd (successor i))) := by
  let pos : 0<p := by omega
  let cap := Nat.le_refl p
  let bound : k≤p-1 := by omega
  let F := fun j : Fin p=>MarkedWithinClass.matching j odd even bound
  let chosen := fun j : Fin p=>(F j).chosen
  let z : Fin k := ⟨0,by omega⟩
  let P := source cap pos chosen
  let Q := donor cap chosen
  have qm (i : Fin p) : Q (i,z)=point odd (successor i) :=
    Prod.ext rfl (MarkedWithinClass.contains (successor i) odd even bound two)
  have pm (i : Fin p) : P (i,z)=point odd i := by
    have edge := neighbor_block pos (Q (i,z)) (label cap i)
    change Block (Q (i,z)) (P (i,z)) at edge
    rw [qm] at edge
    exact one_in_class rfl (symmetric edge) (block_next odd i)
  obtain ⟨G,reg,law,sub⟩ := ApexSystem.from_matchings two even room cap pos prime cap F
  refine ⟨G,reg,sub,?_,?_⟩
  · intro i;exact (law _ _).mpr ⟨z,pm i⟩
  · intro i h
    rcases (law _ _).mp h with ⟨_,nocut,_⟩|⟨a,ha,hb⟩
    · exact nocut ⟨(i,z),pm i,qm i⟩
    · have ca := congrArg Prod.fst ha
      have cb := congrArg Prod.fst hb
      change successor (label cap a.1)=i at ca
      change successor (label cap a.1)=successor i at cb
      have fixed := ca.symm.trans cb
      exact no_reverse (by omega : 3≤p) i i fixed fixed.symm

/-- At order p²+p+1 every even degree from two through p−1 occurs. -/
theorem projective_order {p k : Nat} (odd : p%2=1) (two : 2≤k) (even : k%2=0) (room : k<p)
    (prime : PrimeRuler.PrimeDivisor p) : ExistsAt k (p*p+p+1) := by
  obtain ⟨G,reg,sub,spokes,missing⟩ := first_stage odd two even room prime
  let pick (i : Fin k) : Fin p := ⟨i.val,Nat.lt_trans i.isLt room⟩
  let P (a : Unit×Fin k) : Frame p := .inr (pick a.2)
  let Q (a : Unit×Fin k) : Frame p := .inl (point odd (pick a.2))
  let M (a : Unit×Fin k) : Unit×Fin k := (a.1,PrimePartialCoordinates.flip even a.2)
  have inv (a) : M (M a)=a := Prod.ext rfl (PrimePartialCoordinates.flip_twice even a.2)
  have pinj (a b) (e : P a=P b) : a=b := by
    exact Prod.ext (Subsingleton.elim _ _) (Fin.ext (congrArg (fun i : Fin p=>i.val) (Sum.inr.inj e)))
  have qinj (a b) (e : Q a=Q b) : a=b := by
    exact Prod.ext (Subsingleton.elim _ _)
      (Fin.ext (congrArg (fun u : Vertex p p=>u.1.val) (Sum.inl.inj e)))
  have consecutive (i j : Fin k) (eq : i.val+1=j.val) : successor (pick i)=pick j := by
    have lt : j.val<p := Nat.lt_trans j.isLt room
    apply Fin.ext
    simp [pick,successor,eq,lt]
  have fresh (a) : ¬G.adj (Q a) (Q (M a)) := by
    intro edge
    change G.adj (.inl (point odd (pick a.2))) (.inl (point odd (pick (PrimePartialCoordinates.flip even a.2)))) at edge
    rcases PrimePartialCoordinates.flip_step even a.2 with f|b
    · exact missing (pick a.2) (by simpa only [consecutive _ _ f] using edge)
    · exact missing (pick (PrimePartialCoordinates.flip even a.2)) (by simpa only [consecutive _ _ b] using G.symm edge)
  let ambient := InfinityAmbient.graph (fun i : Fin p=>i) (fun _ _ h=>h) (Nat.le_refl p) prime
  have joinSub (a : Unit×Fin k) : ambient.adj (.inl (Q a)) (.inl (Q (M a))) := by
    let i := a.2
    let j := PrimePartialCoordinates.flip even i
    change point odd (pick i)≠point odd (pick j) ∧ Block (point odd (pick i)) (point odd (pick j))
    have step : i.val+1=j.val ∨ j.val+1=i.val := PrimePartialCoordinates.flip_step even i
    constructor
    · intro e
      have q : i.val=j.val := congrArg (fun u : Vertex p p=>u.1.val) e
      omega
    · rcases step with f|b
      · rw [←consecutive i j f];exact block_next odd _
      · rw [←consecutive j i b];exact symmetric (block_next odd _)
  have oldSub (x y) (h : G.adj x y) : ambient.adj (.inl x) (.inl y) := sub x y h
  have apexSub (a : Unit×Fin k) : ambient.adj (.inr a.1) (.inl (P a)) := True.intro
  let H := ApexSystem.switched G ambient P Q M inv oldSub apexSub joinSub
  apply relabel (by omega) H
  exact ApexDegree.degree G P Q M reg pinj qinj (fun a=>spokes _) fresh
    (by intro a b e;cases e) H (fun _ _=>Iff.rfl)

/-- Every order from the first admissible full class block to projective order
supports an even-regular quadrilateral-free graph. -/
theorem consecutive_orders {p n k : Nat} (prime : TruncatedOrders.Prime p) (odd : p%2=1)
    (two : 2≤k) (even : k%2=0) (room : k<p)
    (low : (k+1)*p≤n) (high : n≤p*p+p+1) : ExistsAt k n := by
  by_cases before : n≤p*p+p
  · exact ApexOrders.consecutive_orders prime odd two even room low before
  · have last : n=p*p+p+1 := by omega
    rw [last]
    exact projective_order odd two even room (PrimeCheck.divisor (by omega) prime.2)

#print axioms projective_order
#print axioms consecutive_orders
end Ramsey552.InfinityOrders
