import LeaveMatrix

/-! Parity of incident edges in no triangle and the involution of a matching leave. -/
namespace Ramsey552.PerfectLeave
open CutIncidence EdgePentagons RegularOrders HostDeletion LeaveMatrix

private theorem double_even {n : Nat} (a : Fin n → Fin n → Int)
    (sym : ∀ i j, a i j = a j i) (diag : ∀ i, a i i = 0) :
    ∃ t : Int, sumF (fun i => sumF (a i)) = 2*t := by
  let up := fun i j : Fin n => if i<j then a i j else 0
  have split (i j : Fin n) : a i j=up i j+up j i := by
    by_cases h : i<j
    · have r : ¬j<i := by omega
      simp [up,h,r]
    · by_cases r : j<i
      · simp [up,h,r,sym i j]
      · have e : i=j := by omega
        subst j
        simp [up,diag]
  have swap : sumF (fun i=>sumF (fun j=>up j i))=sumF (fun i=>sumF (up i)) :=
    sum_exchange (fun i j=>up j i)
  refine ⟨sumF (fun i=>sumF (up i)),?_⟩
  calc
    _ = sumF (fun i=>sumF (fun j=>up i j+up j i)) := by
      apply congrArg sumF
      funext i
      exact congrArg sumF (funext (split i))
    _ = _ := by simp only [sum_add]; rw [swap]; omega

/-- The count of incident edges with zero common neighbors has the parity of k. -/
theorem nontriangle_parity {n k : Nat} (G : Graph (Fin n)) (reg : Degree G k) (v : Fin n) :
    ∃ t : Int, 2*t+sumF (fun i=>inc G v i*entry G v i)=(k:Int) := by
  let T := fun i j : Fin n => inc G v i*(inc G v j*inc G j i)
  have sym (i j : Fin n) : T i j=T j i := by
    unfold T
    rw [inc_symmetric G j i]
    grind +ring
  have diag (i : Fin n) : T i i=0 := by simp [T,inc,G.loopless]
  obtain ⟨t,ht⟩ := double_even T sym diag
  have term (i : Fin n) : sumF (T i)+inc G v i*entry G v i=inc G v i := by
    have scaled : sumF (T i)=inc G v i*mul (inc G) (inc G) v i :=
      sum_left_mul (inc G v i) (fun j=>inc G v j*inc G j i)
    rw [scaled,←Int.mul_add]
    by_cases same : v=i
    · subst i
      simp [inc,G.loopless]
    · have codeg := identity G reg v i
      rw [if_neg same] at codeg
      rw [show mul (inc G) (inc G) v i+entry G v i=1 by omega,Int.mul_one]
  refine ⟨t,?_⟩
  rw [←ht,←sum_add]
  calc
    _ = sumF (fun i=>inc G v i) := congrArg sumF (funext term)
    _ = _ := HostDegrees.degree_fin G reg v

/-- The supplied mate is exactly the unique distinct vertex sharing no neighbor. -/
def IsMatching {n : Nat} (G : Graph (Fin n)) (mate : Fin n→Fin n) : Prop :=
  ∀ i j, Leave G i j ↔ j=mate i

theorem involution {n : Nat} {G : Graph (Fin n)} {mate : Fin n→Fin n}
    (matchL : IsMatching G mate) (i : Fin n) : mate (mate i)=i := by
  have h := (matchL i (mate i)).mpr rfl
  exact ((matchL (mate i) i).mp ((leave_sym G i _).mp h)).symm

theorem different {n : Nat} {G : Graph (Fin n)} {mate : Fin n→Fin n}
    (matchL : IsMatching G mate) (i : Fin n) : i≠mate i :=
  ((matchL i (mate i)).mpr rfl).1

private theorem entry_eq {n : Nat} {G : Graph (Fin n)} {mate : Fin n→Fin n}
    (matchL : IsMatching G mate) (i j : Fin n) :
    entry G i j=(if j=mate i then 1 else 0) := by
  classical
  simp only [entry,matchL i j]

private theorem right {n : Nat} {G : Graph (Fin n)} {mate : Fin n→Fin n}
    (matchL : IsMatching G mate) (i : Fin n) (f : Fin n→Int) :
    sumF (fun j=>f j*entry G i j)=f (mate i) := by
  have term (j : Fin n) : f j*entry G i j=(if j=mate i then f (mate i) else 0) := by
    rw [entry_eq matchL]
    by_cases h : j=mate i <;> simp [h]
  rw [congrArg sumF (funext term),marker]

theorem disjoint {n k : Nat} {G : Graph (Fin n)} (reg : Degree G k)
    {mate : Fin n→Fin n} (matchL : IsMatching G mate) (even : k%2=0) (i : Fin n) :
    ¬G.adj i (mate i) := by
  intro edge
  obtain ⟨t,eq⟩ := nontriangle_parity G reg i
  rw [right matchL i (fun j=>inc G i j)] at eq
  simp [inc,edge] at eq
  omega

theorem commutes {n k : Nat} {G : Graph (Fin n)} (reg : Degree G k)
    {mate : Fin n→Fin n} (matchL : IsMatching G mate) (i j : Fin n) :
    inc G i (mate j)=inc G (mate i) j := by
  have ps (v w : Fin n) : entry G v w=entry G w v := by
    unfold entry
    rw [leave_sym G v w]
  have L : mul (inc G) (entry G) i j=inc G i (mate j) := by
    calc
      _ = sumF (fun z=>inc G i z*entry G j z) := by
        unfold mul
        apply congrArg sumF
        funext z
        rw [ps z j]
      _ = _ := right matchL j (fun z=>inc G i z)
  have R : mul (entry G) (inc G) i j=inc G (mate i) j := by
    calc
      _ = sumF (fun z=>inc G z j*entry G i z) := by
        unfold mul
        apply congrArg sumF
        funext z
        exact Int.mul_comm _ _
      _ = _ := right matchL i (fun z=>inc G z j)
  exact L.symm.trans ((commute G reg i j).trans R)

/-- Squaring the trace on the nonprincipal space gives this equation with c=k−2.
Reduction modulo c forces c to divide 4. -/
theorem no_trace_square (c z : Int) (large : 5≤c)
    (traceSq : (c+2)*(c+2)=c*(z*z)) : False := by
  have eq : c*(z*z-c-4)=4 := by grind +ring
  by_cases pos : 1≤z*z-c-4
  · have b := Int.mul_le_mul_of_nonneg_left pos (show 0≤c by omega)
    rw [Int.mul_one,eq] at b
    omega
  · have b := Int.mul_le_mul_of_nonneg_left (show z*z-c-4≤0 by omega) (show 0≤c by omega)
    rw [eq,Int.mul_zero] at b
    omega

#print axioms nontriangle_parity
#print axioms disjoint
#print axioms commutes
#print axioms no_trace_square
end Ramsey552.PerfectLeave
