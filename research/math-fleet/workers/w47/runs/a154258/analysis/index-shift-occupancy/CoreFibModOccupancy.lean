module

prelude
public import CoreFibModRowCounts
public import Init.Data.List.Perm
public import Init.Data.List.Pairwise
public import Init.Data.Nat.Div.Lemmas
import Init.RCases

@[expose] public section
set_option autoImplicit false
namespace A154258.ResidueCertificate.Core.FibModPeriod

noncomputable def column (k : Nat) (kind : RowKind) (t : Nat) : List Nat :=
  (rows k kind).map (fun s=>(fib s+fib t^2)%fib (6*k))

noncomputable def residueList (k : Nat) : List Nat :=
  column k .zeroColumn 0 ++ ((List.range k).flatMap (fun j=>column k .unit (3*(j+1))) ++
    (nonzeroCols k).flatMap (column k .all))

theorem eligible_residue_mem (k h : Nat) (hk : 0<k) (elig : Eligible h) :
    h%fib (6*k)∈residueList k := by
  obtain ⟨s,t,⟨rs,ct,st,nz,zero⟩,con⟩:=safe_representatives k h hk elig
  have mem (u : RowKind) (allow : restriction u s) : h%fib (6*k)∈column k u t := by
    exact List.mem_map.mpr ⟨s,row_mem k s u hk rs nz allow,con.symm⟩
  cases Nat.decEq t 0 with
  | isTrue h0 =>
    subst t
    apply List.mem_append_left
    apply mem
    exact ⟨by rcases st with z|z <;> omega,zero rfl⟩
  | isFalse hp =>
    apply List.mem_append_right
    cases Nat.decEq (t%3) 0 with
    | isTrue ht =>
      apply List.mem_append_left
      apply List.mem_flatMap.mpr
      obtain ⟨le,_⟩:=ct
      refine ⟨t/3-1,List.mem_range.mpr (by omega),?_⟩
      rw [show 3*(t/3-1+1)=t by omega]
      apply mem
      rcases st with z|z
      · exact z
      · exact False.elim (z ht)
    | isFalse ht =>
      apply List.mem_append_right
      exact List.mem_flatMap.mpr ⟨t,col_mem k t ct ht,mem .all True.intro⟩

theorem residueList_length (k : Nat) (hk : 0<k) :
    (residueList k).length = 24*k*k - 13*k := by
  cases k with
  | zero => omega
  | succ n =>
    let k:=n+1
    change (residueList k).length=24*k*k-13*k
    have lc (j : Nat) : (column k .unit (3*(j+1))).length=6*k-2 := by
      rw [column,List.length_map,rows_length k hk]
    have la (j : Nat) : (column k .all j).length=9*k-4 := by
      rw [column,List.length_map,rows_length k hk]
    unfold residueList
    rw [List.length_append,List.length_append,flat_length _ _ _ lc,flat_length _ _ _ la,
      List.length_range,cols_length k hk,column,List.length_map,rows_length k hk]
    change 6*k-4+(k*(6*k-2)+(2*k-1)*(9*k-4))=24*k*k-13*k
    rw [show 6*k-4=6*n+2 by dsimp [k];omega,show 6*k-2=6*n+4 by dsimp [k];omega,
      show 2*k-1=2*n+1 by dsimp [k];omega,show 9*k-4=9*n+5 by dsimp [k];omega]
    dsimp [k]
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul,Nat.mul_assoc]
    rw [Nat.mul_left_comm n 6 n,Nat.mul_left_comm n 9 n]
    omega

private theorem same_in_window {a d x y : Nat} (hx : a≤x ∧ x<a+d) (hy : a≤y ∧ y<a+d)
    (con : x%d=y%d) : x=y := by
  obtain ⟨i,j,h⟩:=Nat.mod_eq_mod_iff.mp con
  have sub : (x-a)%d=(y-a)%d := Nat.mod_eq_mod_iff.mpr ⟨i,j,by omega⟩
  rw [Nat.mod_eq_of_lt (show x-a<d by omega),Nat.mod_eq_of_lt (show y-a<d by omega)] at sub
  omega

/-- Every interval of L consecutive integers, for L ≤ F_(6k), has at most
24k²-13k distinct eligible Fibonacci shifts, uniformly in its starting point. -/
theorem uniform_occupancy (k a len : Nat) (hk : 0<k) (short : len≤fib (6*k))
    (xs : List Nat) (distinct : xs.Nodup)
    (inside : ∀ x∈xs, a≤x ∧ x<a+len ∧ Eligible x) :
    xs.length≤24*k*k-13*k := by
  let d:=fib (6*k)
  have nod : (xs.map (fun x=>x%d)).Nodup := by
    change List.Pairwise (· ≠ ·) (xs.map (fun x=>x%d))
    apply List.pairwise_map.2
    apply distinct.imp_of_mem
    intro x y hx hy ne eqr
    have bx:=inside x hx
    have by':=inside y hy
    exact ne (same_in_window (d:=d) (a:=a) ⟨bx.1,by dsimp [d];omega⟩
      ⟨by'.1,by dsimp [d];omega⟩ eqr)
  have subset : xs.map (fun x=>x%d) ⊆ residueList k := by
    intro h mem
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp mem
    exact eligible_residue_mem k x hk (inside x hx).2.2
  have h:=nod.length_le_of_subset subset
  rwa [List.length_map,residueList_length k hk] at h

#print axioms eligible_residue_mem
#print axioms uniform_occupancy
end A154258.ResidueCertificate.Core.FibModPeriod
