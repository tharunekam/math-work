import LeaveCutEnergy

/-! In the near-square band, every minimum edge cut of the leave isolates a vertex. -/
namespace Ramsey552.LeaveBandCuts
open EdgePentagons RegularOrders HostDeletion LeaveMatrix LeaveAction LeaveCutEnergy

/-- Every nontrivial cut, oriented with its smaller side first, strictly exceeds
the degree of the zero-codegree graph once n ≥ (k+1)². -/
theorem strict_cut {n k : Nat} (G : Graph (Fin n)) (reg : Degree G k)
    (degree : 2≤k) (band : (k+1)*(k+1)≤n) (side : Fin n→Bool)
    (nontrivial : 2≤sumF (fun i=>bit (side i)))
    (smaller : 2*sumF (fun i=>bit (side i))≤(n:Int)) :
    (n:Int)-(k:Int)*k+k-1<crossing G side := by
  let s:=sumF (fun i=>bit (side i))
  let d:=(n:Int)-(k:Int)*k+k-1
  let δ:=(n:Int)-(k:Int)*k
  have castBand:(((k+1)*(k+1):Nat):Int)≤(n:Int):=by omega
  simp only [Int.natCast_mul,Int.natCast_add,Int.natCast_one] at castBand
  have hi : 2*(k:Int)+1≤δ := by
    have deq : ((k:Int)+1)*((k:Int)+1)=(k:Int)*k+2*k+1 := by grind +ring
    dsimp [δ];omega
  have pn : 0<(n:Int) := by change 2*s≤(n:Int) at smaller;change 2≤s at nontrivial;omega
  have pd : 2<d := by change 2<δ+(k:Int)-1;omega
  change 2≤s at nontrivial
  change 2*s≤(n:Int) at smaller
  change d<crossing G side
  apply Classical.byContradiction
  intro bad
  have upper:=Int.mul_le_mul_of_nonneg_left (show crossing G side≤d by omega) (Int.le_of_lt pn)
  by_cases small:s=2
  · have h:=rounded G reg side 0 ((k:Int)*s) (by change (k:Int)*s=(n:Int)*0+(k:Int)*s;grind +ring)
    change δ*s*((n:Int)-s)+(k:Int)*s*((n:Int)-(k:Int)*s)≤(n:Int)*crossing G side at h
    have eq : δ*s*((n:Int)-s)+(k:Int)*s*((n:Int)-(k:Int)*s)=(n:Int)*(2*d-2) := by
      rw [small];dsimp [d,δ];grind +ring
    rw [eq] at h
    have gap:=Int.mul_pos pn (Int.sub_pos_of_lt pd)
    have e : (n:Int)*(2*d-2)-(n:Int)*d=(n:Int)*(d-2) := by grind +ring
    omega
  · have h:=expansion G reg side
    change δ*s*((n:Int)-s)≤(n:Int)*crossing G side at h
    have t0:=Int.mul_nonneg (Int.mul_nonneg (show 0≤δ by omega) (show 0≤s by omega))
      (show 0≤(n:Int)-2*s by omega)
    have t1:=Int.mul_nonneg (Int.mul_nonneg (show 0≤δ by omega) (Int.le_of_lt pn)) (show 0≤s-3 by omega)
    have t2:=Int.mul_pos pn (show 0<δ-2*(k:Int)+2 by omega)
    have id : 2*(δ*s*((n:Int)-s))-2*((n:Int)*d)=
        (δ*s)*((n:Int)-2*s)+(δ*(n:Int))*(s-3)+(n:Int)*(δ-2*k+2) := by
      change 2*(δ*s*((n:Int)-s))-2*((n:Int)*(δ+(k:Int)-1))=_
      grind +ring
    omega

theorem singleton {n k : Nat} (G : Graph (Fin n)) (reg : Degree G k) (x : Fin n) :
    crossing G (fun j=>decide (j=x))=(n:Int)-(k:Int)*k+k-1 := by
  classical
  let side:=fun j : Fin n=>decide (j=x)
  have pt (i : Fin n) : bit (side i)*act (entry G) (fun j=>1-bit (side j)) i=
      if i=x then sumF (entry G x) else 0 := by
    by_cases eq:i=x
    · subst i
      simp only [side,decide_true,bit,if_true,Int.one_mul]
      unfold act
      apply congrArg sumF;funext j
      by_cases jx:j=x
      · subst j;simp [entry,Leave]
      · simp [jx]
    · simp [side,eq,bit]
  change sumF (fun i=>bit (side i)*act (entry G) (fun j=>1-bit (side j)) i)=_
  rw [congrArg sumF (funext pt),marker]
  have eq:=LeaveDegree.leave_total G reg x;omega

#print axioms strict_cut
#print axioms singleton
end Ramsey552.LeaveBandCuts
