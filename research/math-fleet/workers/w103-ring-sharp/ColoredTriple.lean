import DenseTable

/-! A three-row count for colored rectangles in dense finite tables. -/
namespace Ramsey552.ColoredTriple

private def sumTo : Nat→(Nat→Nat)→Nat
  | 0,_ => 0
  | n+1,f => sumTo n f + f n

private theorem sum_add (n : Nat) (f g : Nat→Nat) :
    sumTo n (fun i=>f i+g i)=sumTo n f+sumTo n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumTo,ih]; omega

private theorem sum_indicator (n c : Nat) :
    sumTo n (fun i=>if c=i then 1 else 0) = if c<n then 1 else 0 := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih =>
    simp only [sumTo,ih]
    by_cases h:c=n <;> by_cases h':c<n <;> by_cases h'':c<n+1 <;> simp [h,h',h''] <;> omega

private theorem sum_bound {n m : Nat} (f : Nat→Nat) (bound : ∀ c<n, f c≤m) :
    sumTo n f≤n*m := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih =>
    rw [sumTo,Nat.succ_mul]
    exact Nat.add_le_add (ih (fun c hc=>bound c (by omega))) (bound n (by omega))

private def fiber {V : Type u} (xs : List V) (row : V→Fin r) (c : Nat) :=
  xs.filter (fun v=>decide ((row v).val=c))

private theorem sum_fiber {V : Type u} (xs : List V) (row : V→Fin r) :
    sumTo r (fun c=>(fiber xs row c).length)=xs.length := by
  induction xs with
  | nil =>
    have le := sum_bound (n:=r) (m:=0) (fun c=>(fiber ([] : List V) row c).length) (by simp [fiber])
    simpa using le
  | cons x xs ih =>
    have split : (fun c=>(fiber (x::xs) row c).length) =
        (fun c=>(if (row x).val=c then 1 else 0)+(fiber xs row c).length) := by
      funext c
      by_cases h : (row x).val=c <;> simp [fiber,h,Nat.add_comm]
    rw [split,sum_add,sum_indicator,if_pos (row x).isLt,ih,List.length_cons]
    omega

private theorem large_fiber {V : Type u} (xs : List V) (row : V→Fin r) (long : r*m<xs.length) :
    ∃ c, m<(fiber xs row c).length := by
  apply Classical.byContradiction
  intro no
  have bound := sum_bound (n:=r) (m:=m) (fun c=>(fiber xs row c).length)
    (fun c _=>Nat.le_of_not_gt (fun large=>no ⟨c,large⟩))
  rw [sum_fiber] at bound
  omega

private theorem members_two {V : Type u} {xs : List V} (nd : xs.Nodup) (len : 1<xs.length) :
    ∃ a∈xs, ∃ b∈xs, a≠b := by
  cases xs with
  | nil => simp at len
  | cons a tail =>
    cases tail with
    | nil => simp at len
    | cons b tail =>
      have no := (List.nodup_cons.mp nd).1
      exact ⟨a,by simp,b,by simp,fun e=>no (by simp [e])⟩

private theorem members_three {V : Type u} {xs : List V} (nd : xs.Nodup) (len : 2<xs.length) :
    ∃ a∈xs, ∃ b∈xs, ∃ c∈xs, a≠b ∧ a≠c ∧ b≠c := by
  cases xs with
  | nil => simp at len
  | cons a tail =>
    cases tail with
    | nil => simp at len
    | cons b tail =>
      cases tail with
      | nil => simp at len
      | cons c tail =>
        have A := (List.nodup_cons.mp nd).1
        have B := (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1
        exact ⟨a,by simp,b,by simp,c,by simp,fun e=>A (by simp [e]),fun e=>A (by simp [e]),
          fun e=>B (by simp [e])⟩

private theorem fiber_color {V : Type u} {xs : List V} {row : V→Fin r} {c : Nat} {a b : V}
    (ha : a∈fiber xs row c) (hb : b∈fiber xs row c) : row a=row b := by
  have A : (row a).val=c := by simpa [fiber,List.mem_filter] using (List.mem_filter.mp ha).2
  have B : (row b).val=c := by simpa [fiber,List.mem_filter] using (List.mem_filter.mp hb).2
  exact Fin.ext (A.trans B.symm)

private theorem triple_count {V : Type u} (xs : List V) (P Q R : V→Bool) :
    xs.countP P+xs.countP Q+xs.countP R ≤ xs.length+
      (xs.filter (fun x=>P x && Q x)).length+(xs.filter (fun x=>P x && R x)).length+
      (xs.filter (fun x=>Q x && R x)).length := by
  induction xs with
  | nil => simp
  | cons v xs ih =>
    cases hP:P v <;> cases hQ:Q v <;> cases hR:R v <;> simp [hP,hQ,hR] at * <;> omega

/-- A monochromatic pair of rows and columns in the available class edges. -/
def Rectangle {t r s : Nat} (E : Fin t→Fin t→Prop) (row : Fin t→Fin r) (col : Fin t→Fin s) : Prop :=
  ∃ i j u v, i≠j ∧ u≠v ∧ row i=row j ∧ col u=col v ∧ E i u ∧ E j u ∧ E i v ∧ E j v

private theorem pair_rectangle {t r s : Nat} (E : Fin t→Fin t→Prop) [DecidableRel E]
    (row : Fin t→Fin r) (col : Fin t→Fin s) {i j : Fin t} (ij : i≠j) (eq : row i=row j)
    (many : s<((List.finRange t).filter (fun v=>decide (E i v) && decide (E j v))).length) :
    Rectangle E row col := by
  let both := (List.finRange t).filter (fun v=>decide (E i v) && decide (E j v))
  obtain ⟨c,hc⟩ := large_fiber both col (m:=1) (by simpa [both] using many)
  obtain ⟨u,hu,v,hv,uv⟩ := members_two (((List.nodup_finRange t).filter _).filter _) hc
  have inU : u∈both := (List.mem_filter.mp hu).1
  have inV : v∈both := (List.mem_filter.mp hv).1
  obtain ⟨iu,ju⟩ : E i u ∧ E j u := by simpa [both] using (List.mem_filter.mp inU).2
  obtain ⟨iv,jv⟩ : E i v ∧ E j v := by simpa [both] using (List.mem_filter.mp inV).2
  exact ⟨i,j,u,v,ij,uv,eq,fiber_color hu hv,iu,ju,iv,jv⟩

/-- Three rows share a color. If every pair intersected in at most s
columns, inclusion-exclusion would bound their combined degrees by t+3s. -/
theorem rectangle {t r s k : Nat} (E : Fin t→Fin t→Prop) [DecidableRel E]
    (row : Fin t→Fin r) (col : Fin t→Fin s) (many : 2*r<t) (dense : t+3*s<3*k)
    (degree : ∀ i, k≤(List.finRange t).countP (fun j=>decide (E i j))) : Rectangle E row col := by
  let xs:=List.finRange t
  obtain ⟨c,hc⟩ := large_fiber xs row (m:=2) (by simpa [xs,Nat.mul_comm] using many)
  obtain ⟨i,hi,j,hj,l,hl,ij,il,jl⟩ := members_three ((List.nodup_finRange t).filter _) hc
  let P (x v : Fin t) := decide (E x v)
  have count := triple_count xs (P i) (P j) (P l)
  have di : k≤xs.countP (P i) := degree i
  have dj : k≤xs.countP (P j) := degree j
  have dl : k≤xs.countP (P l) := degree l
  have size : xs.length=t := by simp [xs]
  by_cases h:s<(xs.filter (fun v=>P i v && P j v)).length
  · exact pair_rectangle E row col ij (fiber_color hi hj) h
  by_cases g:s<(xs.filter (fun v=>P i v && P l v)).length
  · exact pair_rectangle E row col il (fiber_color hi hl) g
  exact pair_rectangle E row col jl (fiber_color hj hl) (by change s<(xs.filter (fun v=>P j v && P l v)).length; omega)

#print axioms rectangle
end Ramsey552.ColoredTriple
