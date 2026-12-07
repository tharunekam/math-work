import AbsoluteStarCosines

namespace Erdos132.AbsoluteStar
open Real

noncomputable def arg (k : Nat) (a : Int) : ℝ := (((k : Int)*a : Int) : ℝ)*π/30
noncomputable def xsum (k : Nat) (w : List Int) : ℝ := (w.map (fun i => Real.cos (arg k i))).sum
noncomputable def ysum (k : Nat) (w : List Int) : ℝ := (w.map (fun i => Real.sin (arg k i))).sum
noncomputable def square (k : Nat) (w : List Int) : ℝ := xsum k w ^ 2 + ysum k w ^ 2

private theorem integer_cosine (a : Int) :
    ((interval a).1 : ℝ) ≤ 1000*Real.cos ((a:ℝ)*π/30) ∧
    1000*Real.cos ((a:ℝ)*π/30) ≤ ((interval a).2 : ℝ) := by
  have lo : 0≤a%60 := Int.emod_nonneg _ (by decide)
  have hi : a%60<60 := Int.emod_lt_of_pos _ (by decide)
  let i : Fin 60 := ⟨(a%60).toNat, by omega⟩
  have ei : (i.val:Int)=a%60 := Int.toNat_of_nonneg lo
  have div : a=(i.val:Int)+60*(a/60) := by omega
  have realDiv : (a:ℝ)=(i.val:ℝ)+60*((a/60:Int):ℝ) := by exact_mod_cast div
  have cyc : Real.cos ((a:ℝ)*π/30) = Real.cos ((i.val:ℝ)*π/30) := by
    calc
      _ = Real.cos ((i.val:ℝ)*π/30+((a/60:Int):ℝ)*(2*π)) := by
        congr 1
        rw [realDiv]
        ring
      _ = _ := Real.cos_add_int_mul_two_pi _ _
  have eq : interval a = interval (i.val:Int) := by
    rw [ei]
    simp [interval]
  rw [eq,cyc]
  exact physical_cosine_intervals i

private theorem sum_lower (w : List Int) (f : Int→Int) (g : Int→ℝ)
    (h : ∀ i, (f i : ℝ)≤g i) : ((w.map f).sum : ℝ) ≤ (w.map g).sum := by
  induction w with
  | nil => simp
  | cons i tail ih => simpa only [List.map_cons, List.sum_cons, Int.cast_add] using add_le_add (h i) ih

private theorem sum_upper (w : List Int) (g : Int→ℝ) (f : Int→Int)
    (h : ∀ i, g i≤(f i : ℝ)) : (w.map g).sum ≤ ((w.map f).sum : ℝ) := by
  induction w with
  | nil => simp
  | cons i tail ih => simpa only [List.map_cons, List.sum_cons, Int.cast_add] using add_le_add (h i) ih

noncomputable def dotRow (k : Nat) (a : Int) (u : List Int) : ℝ :=
  (u.map (fun b => 1000*Real.cos (arg k (a-b)))).sum

noncomputable def dotTable (k : Nat) (u v : List Int) : ℝ :=
  (u.map (fun a => dotRow k a v)).sum

theorem dotRow_eq (k : Nat) (a : Int) (v : List Int) :
    dotRow k a v = 1000*(Real.cos (arg k a)*xsum k v+Real.sin (arg k a)*ysum k v) := by
  induction v with
  | nil => simp [dotRow,xsum,ysum]
  | cons b v ih =>
    have sub : arg k (a-b)=arg k a-arg k b := by unfold arg; push_cast; ring
    change 1000*Real.cos (arg k (a-b)) + dotRow k a v =
      1000*(Real.cos (arg k a)*(Real.cos (arg k b)+xsum k v)+Real.sin (arg k a)*(Real.sin (arg k b)+ysum k v))
    rw [ih,sub,Real.cos_sub]
    ring

theorem dotTable_eq (k : Nat) (u v : List Int) :
    dotTable k u v=1000*(xsum k u*xsum k v+ysum k u*ysum k v) := by
  induction u with
  | nil => simp [dotTable,xsum,ysum]
  | cons a u ih =>
    change dotRow k a v+dotTable k u v =
      1000*((Real.cos (arg k a)+xsum k u)*xsum k v+(Real.sin (arg k a)+ysum k u)*ysum k v)
    rw [dotRow_eq,ih]
    ring

theorem genuine_squared_bounds (k : Nat) (w : List Int) :
    (sqBound false k w : ℝ) ≤ 1000*square k w ∧ 1000*square k w ≤ (sqBound true k w : ℝ) := by
  have lo : (sqBound false k w : ℝ) ≤ dotTable k w w := by
    unfold sqBound dotTable
    apply sum_lower
    intro a
    unfold dotRow
    apply sum_lower
    intro b
    exact (integer_cosine ((k:Int)*(a-b))).1
  have hi : dotTable k w w ≤ (sqBound true k w : ℝ) := by
    unfold sqBound dotTable
    apply sum_upper
    intro a
    unfold dotRow
    apply sum_upper
    intro b
    exact (integer_cosine ((k:Int)*(a-b))).2
  rw [dotTable_eq] at lo hi
  simpa [square,pow_two] using And.intro lo hi

theorem genuine_714_conjugate_violations (row : Row) (mem : row∈census) :
    ∃ w : Nat, check row w=true ∧
      square (w/64) (displacement (sites row) 5 (if row.q1>0 then 3 else 1)) <
      square (w/64) (displacement (sites row) ((w/8)%8) (w%8)) := by
  obtain ⟨w,h⟩ := every_star_has_a_larger_conjugate_interval row mem
  refine ⟨w,h,?_⟩
  have gap := h
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at gap
  have rg : (sqBound true (w/64) (displacement (sites row) 5 (if row.q1>0 then 3 else 1)) : ℝ) <
      (sqBound false (w/64) (displacement (sites row) ((w/8)%8) (w%8)) : ℝ) := by exact_mod_cast gap.2
  linarith [(genuine_squared_bounds (w/64) (displacement (sites row) 5 (if row.q1>0 then 3 else 1))).2,
    (genuine_squared_bounds (w/64) (displacement (sites row) ((w/8)%8) (w%8))).1]

#print axioms integer_cosine
#print axioms genuine_squared_bounds
#print axioms genuine_714_conjugate_violations
end Erdos132.AbsoluteStar
