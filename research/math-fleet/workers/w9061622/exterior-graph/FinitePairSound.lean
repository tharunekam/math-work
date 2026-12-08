module
public import FinitePairScan
@[expose] public section
namespace Erdos552.FinitePairScan

private theorem residue {h a b B : Nat} (ap : 0<a) (ab : a<b) (eq : h+a+b=b*B) :
    b-h%b=a := by
  have bp : 0<b := by omega
  have rem := Nat.mod_lt h bp
  have zero : (h%b+a)%b=0 := by
    rw [Nat.mod_add_mod]
    have e := congrArg (fun t => t%b) eq
    simpa [Nat.add_mod_right,Nat.mul_mod_right] using e
  by_cases small : h%b+a<b
  · rw [Nat.mod_eq_of_lt small] at zero
    omega
  · have lt : h%b+a-b<b := by omega
    rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt lt] at zero
    omega

/-- Completeness of the search follows from divisibility, the two
equitable class sums, and the nonreturning-walk bound on the low class. -/
theorem incompatible {p q a b A B alpha beta gamma delta : Nat}
    (computed : rejectDegree q=true) (minq : 6≤q)
    (positive : 0<a) (ordered : a<b) (gap : q+4<a+b)
    (mass : q*q+q+1+a+b=4*p)
    (low : a*A=4*p) (high : b*B=4*p)
    (balance : a*gamma=b*beta)
    (ca : A=q+1+alpha+gamma) (cb : B=q+1+beta+delta)
    (wedge : alpha*alpha+beta*gamma+1≤A+alpha+beta) : False := by
  let h := q*q+q+1
  have eq : h+a+b=b*B := mass.trans high.symm
  have bpos : 0<b := by omega
  have bb := Nat.mul_le_mul_left b (show q+1≤B by omega)
  have bound : b≤q+2 := by
    apply Classical.byContradiction
    intro no
    have le : q+3≤b := by omega
    have cmp := Nat.mul_le_mul_right (q-1) le
    have transform : b*(q-1)+2*b=b*(q+1) := by
      rw [Nat.mul_comm 2 b,←Nat.mul_add]; congr 1; omega
    have prod : (q+3)*(q-1)+3=q*q+2*q := by
      obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (show 1≤q by omega)
      simp only [Nat.add_sub_cancel_left]
      grind only
    dsimp [h] at eq
    omega
  have inrange : b ∈ List.range' (q/2+3) (q-q/2) := by
    apply List.mem_range'.2
    exact ⟨b-(q/2+3),by omega,by omega⟩
  have row := List.all_eq_true.mp computed b inrange
  have ar := residue positive ordered eq
  have divlow : (h+a+b)/a=A := by rw [show h+a+b=a*A from mass.trans low.symm,Nat.mul_div_cancel_left _ positive]
  have divhigh : (h+a+b)/b=B := by rw [eq,Nat.mul_div_cancel_left _ bpos]
  have modfour : (h+a+b)%4=0 := by rw [mass,Nat.mul_mod_right]
  have modlow : (h+a+b)%a=0 := by rw [show h+a+b=a*A from mass.trans low.symm,Nat.mul_mod_right]
  change rejectWeight q b=true at row
  unfold rejectWeight at row
  change (if b-h%b=b ∨ b-h%b+b≤q+4 ∨ (h+(b-h%b)+b)%4≠0 ∨
    (h+(b-h%b)+b)%(b-h%b)≠0 ∨ h+(b-h%b)+b<b*(q+1) then true else
    (List.range ((h+(b-h%b)+b)/b-q)).all (rejectBeta q (b-h%b) b ((h+(b-h%b)+b)/(b-h%b))))=true at row
  rw [ar,if_neg (by omega),divlow,divhigh] at row
  have t := List.all_eq_true.mp row beta (List.mem_range.mpr (by omega))
  have dm : (b*beta)%a=0 := by rw [←balance,Nat.mul_mod_right]
  have dg : (b*beta)/a=gamma := by rw [←balance,Nat.mul_div_cancel_left _ positive]
  have al : A-(q+1+gamma)=alpha := by omega
  simp only [rejectBeta,dm,dg,al,decide_eq_true_eq] at t
  omega

#print axioms incompatible
end Erdos552.FinitePairScan
