import MatchingOrder
import CycleCharts

/-! Ordered triangle incidence gives an actual forbidden family at excess one. -/
namespace Ramsey552.MatchingTriangles
open CutIncidence EdgePentagons RegularOrders HostDeletion LeaveMatrix PerfectLeave MatchingOrder

private def triple {n : Nat} (f : Fin n → Fin n → Fin n → Int) :=
  sumF (fun i=>sumF (fun j=>sumF (f i j)))

private theorem rotate {n : Nat} (f : Fin n→Fin n→Fin n→Int) :
    triple f=triple (fun i j k=>f k i j) := by
  unfold triple
  rw [sum_exchange (fun i j=>sumF (f i j))]
  apply congrArg sumF;funext i
  exact sum_exchange (fun j k=>f j i k)

private theorem triple_add {n : Nat} (f g : Fin n→Fin n→Fin n→Int) :
    triple (fun i j k=>f i j k+g i j k)=triple f+triple g := by
  simp only [triple,sum_add]

private theorem divisible {n : Nat} (f : Fin n→Fin n→Fin n→Int)
    (cyc : ∀i j k,f i j k=f k i j) (diagZero : ∀i j,f i i j=0) :
    ∃ t:Int,triple f=3*t := by
  let a := fun i j k : Fin n=>if i<j ∧ i<k then f i j k else 0
  have one (i j k : Fin n) : f i j k=a i j k+a k i j+a j k i := by
    have rot := cyc i j k
    have rot2 := cyc k i j
    by_cases e:i=j
    · subst j
      simp [a,diagZero] at *
      first | omega | (split <;> omega) | (intro; omega)
    by_cases g:i=k
    · subst k
      simp [a,diagZero] at *
      first | omega | (split <;> omega) | (intro; omega)
    by_cases h:j=k
    · subst k
      simp [a,diagZero] at *
      first | omega | (split <;> omega) | (intro; omega)
    by_cases l:i<j ∧ i<k
    · have nl : ¬(k<i ∧ k<j) := by omega
      have nl2 : ¬(j<k ∧ j<i) := by omega
      simp [a,l,nl,nl2]
    · by_cases m:k<i ∧ k<j
      · have nl : ¬(j<k ∧ j<i) := by omega
        simp [a,l,m,nl,rot]
      · have o : j<k ∧ j<i := by omega
        simp [a,l,m,o,rot,rot2]
  have id : f=(fun i j k=>a i j k+a k i j+a j k i) :=
    funext (fun i=>funext (fun j=>funext (one i j)))
  have r := rotate a
  have s := rotate (fun i j k=>a k i j)
  refine ⟨triple a,?_⟩
  rw [id,triple_add,triple_add]
  omega

/-- For any even regular degree at this order, three divides the number of vertex-edge incidences. -/
theorem three_dvd {n k : Nat} (G : Graph (Fin n)) (reg : Degree G k)
    (order : n+k=k*k+2) (even : k%2=0) : ∃t:Int, (n:Int)*k=3*t := by
  obtain ⟨mate,h⟩ := exists_matching G reg order
  let T := fun i j k : Fin n=>inc G i j*(inc G j k*inc G k i)
  have cyc (i j a : Fin n) : T i j a=T a i j := by unfold T;grind +ring
  have diag (i j : Fin n) : T i i j=0 := by simp [T,inc,G.loopless]
  obtain ⟨t,ht⟩ := divisible T cyc diag
  have term (i j : Fin n) : sumF (T i j)=inc G i j := by
    have fact : sumF (T i j)=inc G i j*mul (inc G) (inc G) j i :=
      sum_left_mul (inc G i j) (fun a=>inc G j a*inc G a i)
    rw [fact]
    by_cases ed : G.adj i j
    · have ne : j≠i := fun e=>by subst j;exact G.loopless _ ed
      have nleave : ¬Leave G j i := by
        intro l
        have eq := (h i j).mp ((leave_sym G j i).mp l)
        exact disjoint reg h even i (eq ▸ ed)
      have ce := identity G reg j i
      simp [entry,nleave,ne] at ce
      rw [ce,Int.mul_one]
    · simp [inc,ed]
  have at_vertex (i : Fin n) : sumF (fun j=>sumF (T i j))=(k:Int) :=
    (congrArg sumF (funext (term i))).trans (HostDegrees.degree_fin G reg i)
  have count : triple T=(n:Int)*k := by
    unfold triple
    rw [congrArg sumF (funext at_vertex)]
    have scale := sum_left_mul (k:Int) (fun _ : Fin n=>(1:Int))
    simp only [Int.mul_one,CycleCharts.sum_one] at scale
    exact scale.trans (Int.mul_comm _ _)
  exact ⟨t,count.symm.trans ht⟩

/-- This graph-level infinite family uses no spectral facts or quotient hypotheses. -/
theorem excluded {n k : Nat} (G : Graph (Fin n)) (reg : Degree G k)
    (order : n+k=k*k+2) (even : k%2=0) (three : k%3≠0) : False := by
  obtain ⟨t,eq⟩ := three_dvd G reg order even
  have castOrder := congrArg Int.ofNat order
  change ((n+k:Nat):Int)=((k*k+2:Nat):Int) at castOrder
  simp only [Int.natCast_add,Int.natCast_mul] at castOrder
  have div : (n:Int)*k%3=0 := by omega
  have step := Int.mul_emod (n:Int) (k:Int) 3
  have add := Int.add_emod (n:Int) (k:Int) 3
  have kk := Int.mul_emod (k:Int) (k:Int) 3
  have inc2 := Int.add_emod ((k:Int)*k) 2 3
  have congr := congrArg (fun x : Int=>x%3) castOrder
  by_cases one : (k:Int)%3=1
  · rw [one] at step add kk
    simp at kk
    omega
  · have two : (k:Int)%3=2 := by omega
    rw [two] at step add kk
    simp at kk
    omega

#print axioms three_dvd
#print axioms excluded
end Ramsey552.MatchingTriangles
