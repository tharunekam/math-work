import PrimeLeaveRigidity
import PrimeRelationAutos

/-! A transitive relation on a set of odd prime cardinality admits a cyclic
labeling. Applied to the zero-common-neighbor relation this excludes all
vertex-transitive leaves at regular degree at least three. -/
namespace Ramsey552.PrimeTransitiveLeave
open Lean.Grind PrimeOrbit PrimeCauchy PrimeRelationAutos EdgePentagons RegularOrders
variable {p:Nat} [NeZero p]

private theorem power_add {X:Type} (d:Ops X) (g:X) (m n:Nat) :
    pow d g (m+n)=d.mul (pow d g m) (pow d g n) := by
  induction m with
  | zero => rw [Nat.zero_add,pow,d.left]
  | succ m ih => rw [Nat.succ_add,pow,ih,pow,d.assoc]

omit [NeZero p] in
private theorem power_mod {X:Type} (d:Ops X) (g:X) (period:pow d g p=d.e) (m:Nat) :
    pow d g (m%p)=pow d g m := by
  have multiples (n:Nat):pow d g (p*n)=d.e:=by
    induction n with
    | zero => rfl
    | succ n ih => rw [Nat.mul_succ,power_add,ih,period,d.left]
  calc
    _=d.mul (pow d g (m%p)) (pow d g (p*(m/p))) := by rw [multiples,d.right]
    _=pow d g (m%p+p*(m/p)) := (power_add ..).symm
    _=pow d g m := congrArg _ (Nat.mod_add_div _ _)

theorem chart_of_element (big:1<p) (prime:PrimeRuler.PrimeDivisor p) (R:Fin p→Fin p→Prop)
    (g:Auto R) (nontrivial:g≠(ops R).e) (period:pow (ops R) g p=(ops R).e) :
    ∃lab back:Fin p→Fin p,(∀i,lab (back i)=i) ∧ (∀i,back (lab i)=i) ∧
      ∀i j s,R (lab (i+s)) (lab (j+s)) ↔ R (lab i) (lab j) := by
  classical
  let d:=ops R
  let gAt (i:Fin p):Auto R:=pow d g i.val
  let act (i x:Fin p):Fin p:=(gAt i).f x
  have az (x:Fin p):act 0 x=x:=rfl
  have acc (i j x:Fin p):act (i+j) x=act i (act j x):=by
    change (pow d g ((i.val+j.val)%p)).f x=(pow d g i.val).f ((pow d g j.val).f x)
    rw [power_mod d g period,power_add];rfl
  have moved:∃x,g.f x≠x:=by
    apply Classical.byContradiction;intro no
    apply nontrivial;apply PrimeRelationAutos.ext
    intro x;apply Classical.byContradiction;intro ne;exact no ⟨x,ne⟩
  obtain ⟨x,motion⟩:=moved
  let lab (i:Fin p):=act i x
  have first:act 1 x=g.f x:=by
    have one:(1:Fin p).val=1:=Nat.mod_eq_of_lt big
    change (pow d g (1:Fin p).val).f x=g.f x
    rw [one,pow,pow,d.right]
  have inj:∀i j,lab i=lab j→i=j:=by
    rcases fixed_or_injective big prime act az acc x with fixed|inj
    · exact (motion (first.symm.trans (fixed 1))).elim
    · exact inj
  have onto (y:Fin p):∃i,lab i=y:=by
    apply Classical.byContradiction;intro missing
    have distinct:((List.finRange p).map lab).Nodup:=List.pairwise_map.mpr
      ((List.nodup_finRange _).imp (fun ne eq=>ne (inj _ _ eq)))
    have out:y∉(List.finRange p).map lab:=by
      intro h;obtain ⟨i,_,eq⟩:=List.mem_map.mp h;exact missing ⟨i,eq⟩
    have count:=(List.nodup_cons.mpr ⟨out,distinct⟩).length_le_of_subset
      (l₂:=List.finRange p) (fun {_} _=>List.mem_finRange _)
    simp at count;omega
  let back (y:Fin p):=(onto y).choose
  have hit (y:Fin p):lab (back y)=y:=(onto y).choose_spec
  refine ⟨lab,back,hit,fun i=>inj _ _ (hit _),?_⟩
  intro i j s
  have labshift (v:Fin p):lab (v+s)=(gAt s).f (lab v):=by
    change act (v+s) x=act s (act v x)
    rw [Lean.Grind.Fin.add_comm v,acc]
  rw [labshift,labshift];apply (gAt s).valid

theorem chart (big:1<p) (prime:PrimeRuler.PrimeDivisor p) (R:Fin p→Fin p→Prop) (tran:Transitive R) :
    ∃lab back:Fin p→Fin p,(∀i,lab (back i)=i) ∧ (∀i,back (lab i)=i) ∧
      ∀i j s,R (lab (i+s)) (lab (j+s)) ↔ R (lab i) (lab j) := by
  classical
  obtain ⟨xs,nd,full⟩:=enumerate R
  let d:=ops R
  obtain ⟨g,nontrivial,period⟩:=cauchy d big prime xs nd full (divisible R tran xs nd full)
  exact chart_of_element big prime R g nontrivial period

theorem degree_of_chart {k:Nat} (big:2<p) (odd:p%2=1) (prime:PrimeRuler.PrimeDivisor p)
    (G:Graph (Fin p)) (reg:Degree G k) (lab back:Fin p→Fin p)
    (r:∀i,lab (back i)=i) (l:∀i,back (lab i)=i)
    (cycle:∀i j s,LeaveMatrix.Leave G (lab (i+s)) (lab (j+s)) ↔ LeaveMatrix.Leave G (lab i) (lab j)) : k≤2 := by
  have inj (i j:Fin p) (e:lab i=lab j):i=j:=by simpa only [l] using congrArg back e
  let H:=transport G lab inj
  have regular:Degree H k:=transport_degree reg back lab r l
  have leave (i j:Fin p):LeaveMatrix.Leave H i j ↔ LeaveMatrix.Leave G (lab i) (lab j):=by
    constructor
    · rintro ⟨diff,none⟩
      refine ⟨fun e=>diff (inj i j e),?_⟩
      rintro ⟨x,a,b⟩;apply none
      refine ⟨back x,?_,?_⟩
      · change G.adj (lab i) (lab (back x));rwa [r]
      · change G.adj (lab j) (lab (back x));rwa [r]
    · rintro ⟨diff,none⟩
      exact ⟨fun e=>diff (congrArg lab e),fun ⟨x,a,b⟩=>none ⟨lab x,a,b⟩⟩
  apply PrimeLeaveRigidity.degree_bound big odd prime H regular
  intro i j s;rw [leave,leave];exact cycle i j s

theorem degree_bound {k:Nat} (big:2<p) (odd:p%2=1) (prime:PrimeRuler.PrimeDivisor p)
    (G:Graph (Fin p)) (reg:Degree G k) (vertex_transitive: Transitive (LeaveMatrix.Leave G)) : k≤2 := by
  obtain ⟨lab,back,r,l,cycle⟩:=chart (by omega) prime _ vertex_transitive
  exact degree_of_chart big odd prime G reg lab back r l cycle

theorem group_order {k:Nat} (big:2<p) (odd:p%2=1) (prime:PrimeRuler.PrimeDivisor p)
    (G:Graph (Fin p)) (reg:Degree G k) (high:2<k) (xs:List (Auto (LeaveMatrix.Leave G)))
    (nd:xs.Nodup) (full:∀a,a∈xs) : ¬ p∣xs.length := by
  intro div
  have zero:(OfNat.ofNat xs.length:Fin p)=0 := by
    apply Fin.ext;change xs.length%p=0%p;rw [Nat.mod_eq_zero_of_dvd div,Nat.zero_mod]
  obtain ⟨g,ne,per⟩:=cauchy (ops (LeaveMatrix.Leave G)) (by omega) prime xs nd full zero
  obtain ⟨lab,back,r,l,cy⟩:=chart_of_element (by omega) prime _ g ne per
  have low:=degree_of_chart big odd prime G reg lab back r l cy;omega

#print axioms group_order
#print axioms chart
#print axioms degree_bound
end Ramsey552.PrimeTransitiveLeave
