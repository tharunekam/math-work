import QuotientMoments

/-! At every order of excess two, the zero-codegree relation has precisely two
neighbors at every vertex. This follows from the actual regular graph and the adjacency
square identity, with no prescribed partition or cyclic labeling. -/
namespace Ramsey552.LeaveDegree
open CutIncidence EdgePentagons RegularOrders HostDeletion LeaveMatrix

private theorem total_one (n : Nat) : total n (fun _=>1)=(n:Int) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [total,ih]

private theorem total_eq (n : Nat) {f g : Nat→Int} (h : ∀i<n,f i=g i) : total n f=total n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [total]
    rw [ih (fun i hi => h i (by omega)),h n (by omega)]

private theorem sum_one (n : Nat) : sumF (fun _ : Fin n => 1)=(n:Int) := by
  unfold sumF
  exact (total_eq n (g:=fun _=>1) (fun i hi=>by simp [hi])).trans (total_one n)

theorem leave_total {n k : Nat} (G : Graph (Fin n)) (regular : Degree G k) (x : Fin n) :
    (k:Int)*k+sumF (entry G x)=(n:Int)+k-1 := by
  have degrees (v : Fin n) : sumF (inc G v)=(k:Int) := HostDegrees.degree_fin G regular v
  have square : sumF (fun z=>mul (inc G) (inc G) x z)=(k:Int)*k := by
    unfold mul
    rw [sum_exchange]
    simp only [sum_left_mul,degrees]
    calc
      _ = sumF (fun u=>(k:Int)*inc G x u) := congrArg sumF (funext (fun u=>Int.mul_comm _ _))
      _ = _ := by rw [sum_left_mul,degrees]
  have diag : sumF (fun z : Fin n=>if x=z then (k:Int)-1 else 0)=(k:Int)-1 := by
    calc
      _ = sumF (fun z : Fin n=>if z=x then (k:Int)-1 else 0) := by
        congr 1;funext z;by_cases equal : z=x <;> simp [equal,Ne.symm]
      _ = _ := marker x _
  have summed := congrArg sumF (funext (fun z=>identity G regular x z))
  simp only [sum_add,square,diag,sum_one] at summed
  omega

private def hits : Nat → (Nat→Bool) → List Nat
  | 0,_ => []
  | n+1,p => if p n then n::hits n p else hits n p

private theorem hits_mem (p : Nat→Bool) (n i : Nat) :
    i∈hits n p ↔ i<n ∧ p i=true := by
  induction n with
  | zero => simp [hits]
  | succ n ih =>
    cases h : p n
    · simp only [hits,h,Bool.false_eq_true,ite_false,ih]
      constructor
      · rintro ⟨hi,hp⟩;exact ⟨by omega,hp⟩
      · rintro ⟨hi,hp⟩
        have ne : i≠n := fun eq => by subst i; simp_all
        exact ⟨by omega,hp⟩
    · simp [hits,h,ih]
      constructor
      · rintro (rfl|⟨hi,pi⟩)
        · simp [h]
        · exact ⟨by omega,pi⟩
      · rintro ⟨hi,pi⟩
        by_cases eq : i=n
        · exact Or.inl eq
        · exact Or.inr ⟨by omega,pi⟩

private theorem hits_distinct (p : Nat→Bool) (n : Nat) : (hits n p).Nodup := by
  induction n with
  | zero => simp [hits]
  | succ n ih => cases h : p n <;> simp [hits,h,ih,hits_mem]

private theorem hits_count (p : Nat→Bool) (n : Nat) :
    ((hits n p).length:Int)=total n (fun i=>if p i then 1 else 0) := by
  induction n with
  | zero => rfl
  | succ n ih => cases h : p n <;> simp [hits,h,total,ih,Int.natCast_succ]

private theorem list_two {V : Type} (xs : List V) (length : xs.length=2) :
    ∃ u v,xs=[u,v] := by
  cases xs with
  | nil => simp at length
  | cons u rest =>
    cases rest with
    | nil => simp at length
    | cons v tail =>
      have empty : tail=[] := List.length_eq_zero_iff.mp (by simpa using length)
      exact ⟨u,v,by rw [empty]⟩

/-- All zero-codegree pairs are counted. The two selected vertices are
distinct, and every such neighbor is one of them. -/
theorem exactly_two_of_excess {n k : Nat} (G : Graph (Fin n)) (regular : Degree G k)
    (excess : n+k=k*k+3) (x : Fin n) :
    ∃ a b : Fin n, a≠b ∧ ∀ z,Leave G x z ↔ z=a ∨ z=b := by
  classical
  let p (i : Nat) : Bool := if hi:i<n then decide (Leave G x ⟨i,hi⟩) else false
  have mass := leave_total G regular x
  have castExcess := congrArg Int.ofNat excess
  change ((n+k : Nat) : Int) = ((k*k+3 : Nat) : Int) at castExcess
  simp only [Int.natCast_add,Int.natCast_mul] at castExcess
  have two : sumF (entry G x)=2 := by omega
  have eq : total n (fun i=>if p i then 1 else 0) = sumF (entry G x) := by
    unfold sumF
    apply total_eq
    intro i hi; simp [p,hi,entry]
  have count := hits_count p n
  rw [eq,two] at count
  obtain ⟨i,j,list⟩ := list_two (hits n p) (by omega)
  have im : i∈hits n p := by simp [list]
  have jm : j∈hits n p := by simp [list]
  have hI := (hits_mem p _ _).mp im
  have hJ := (hits_mem p _ _).mp jm
  have no := hits_distinct p n
  rw [list] at no
  have ij : i≠j := by simpa using no
  refine ⟨⟨i,hI.1⟩,⟨j,hJ.1⟩,fun h=>ij (congrArg Fin.val h),?_⟩
  intro z
  have owned : z.val∈hits n p ↔ Leave G x z := by simp [hits_mem,p,z.isLt]
  rw [←owned,list]
  simp [Fin.ext_iff]

/-- The order-59, degree-eight instance. -/
theorem exactly_two (G : Graph (Fin 59)) (regular : Degree G 8) (x : Fin 59) :
    ∃ a b : Fin 59, a≠b ∧ ∀ z,Leave G x z ↔ z=a ∨ z=b :=
  exactly_two_of_excess G regular (by decide) x

#print axioms exactly_two_of_excess
#print axioms leave_total
#print axioms exactly_two
end Ramsey552.LeaveDegree
