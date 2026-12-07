import Regular14SharpCounts
import Regular14PhysicalOffsets

namespace Erdos132.RegularFourteenPinSound

open RegularFourteenOffsets RegularFourteenOffsets.Cubic RegularFourteenCoreCounts
open scoped Classical

private theorem rowChecked (v : Bool) (i : Fin (if v then 7 else 8)) :
    pinRow v i.val=true := by
  cases v with
  | false => fin_cases i <;> first | exact vertex_pin_0 | exact vertex_pin_1 | exact vertex_pin_2 |
      exact vertex_pin_3 | exact vertex_pin_4 | exact vertex_pin_5 | exact vertex_pin_6 | exact vertex_pin_7
  | true => fin_cases i <;> first | exact edge_pin_0 | exact edge_pin_1 | exact edge_pin_2 |
      exact edge_pin_3 | exact edge_pin_4 | exact edge_pin_5 | exact edge_pin_6

private theorem pinChecked (v : Bool) (i j : Fin (if v then 7 else 8)) (a c : Fin 7) :
    pins v i.val j.val a.val c.val=true := by
  have row := rowChecked v i
  unfold pinRow at row
  exact List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp row _ (List.mem_range.mpr j.isLt))
    _ (List.mem_range.mpr a.isLt)) _ (List.mem_range.mpr c.isLt)

noncomputable def H (v : Bool) : ℝ := if v then 2*Real.cos (RegularFourteenOffsets.angle/2) else 1
noncomputable def oldLength (i : Nat) : ℝ := value generator (old i)
noncomputable def spokeLength (v : Bool) (b : ℝ) (i : Nat) : ℝ :=
  1+b^2-b*H v*value generator (vAt v i)

theorem H_square (v : Bool) : value generator (scale v)=(H v)^2 := by
  cases v with
  | false => simp [scale,H,value,constant]
  | true =>
    have step : RegularFourteenOffsets.angle=2*(RegularFourteenOffsets.angle/2) := by ring
    change value generator edgeScale=(2*Real.cos (RegularFourteenOffsets.angle/2))^2
    simp only [edgeScale,value,Int.cast_ofNat,Int.cast_one,Int.cast_zero,one_mul,zero_mul,add_zero]
    unfold generator cosTrace
    simp only [Nat.cast_one,one_mul]
    conv_lhs => rw [step,Real.cos_two_mul]
    ring

/-- A pair of distinct primary hits is possible only at the vertex phase.
It forces a nonidentity chord ratio and excludes every third distinct hit. -/
theorem two {v : Bool} (i j : Fin (if v then 7 else 8)) (a c : Fin 7)
    (b : ℝ) (ji : j.val<i.val) (distinct : oldLength a.val≠oldLength c.val)
    (nonunit : b^2≠1) (one : spokeLength v b i.val=oldLength a.val)
    (two : spokeLength v b j.val=oldLength c.val) :
    v=false ∧ (∃u : Fin 7,∃w : Fin 7,u≠w ∧ oldLength u.val=b^2*oldLength w.val) ∧
    (∀s : Fin 8,∀l : Fin 7,spokeLength false b s.val=oldLength l.val → s.val=i.val ∨ s.val=j.val) := by
  let h := scale v
  let w := vAt v i.val
  let dy := sub (vAt v j.val) w
  let x := sub (old a.val) (old c.val)
  let yi := mul h (sq dy)
  let test := residual h x dy yi
  have xa : value generator x=b*H v*value generator dy := by
    change value generator (sub (old a.val) (old c.val))=b*H v*value generator (sub (vAt v j.val) (vAt v i.val))
    rw [value_sub,value_sub]
    unfold spokeLength oldLength at one two
    linear_combination -one+two
  have yn : value generator yi=(H v*value generator dy)^2 := by
    dsimp only [yi,h]
    rw [value_mul generator_cubic,H_square,value_sq generator_cubic]
    ring
  have xn : value generator x≠0 := by
    dsimp only [x]
    rw [value_sub]
    exact sub_ne_zero.mpr distinct
  have zn : H v*value generator dy≠0 := by
    intro zero
    exact xn (by rw [xa,mul_assoc,zero,mul_zero])
  have pos : value generator yi≠0 := by rw [yn];exact pow_ne_zero 2 zn
  have ratio : value generator (sq x)=b^2*value generator yi := by
    rw [value_sq generator_cubic,xa,yn];ring
  have residual_zero (w' l : Cubic) (hit : 1+b^2-b*H v*value generator w'=value generator l) :
      value generator (test w' l)=0 := by
    dsimp only [test,residual]
    simp only [value_add,value_sub,value_mul generator_cubic,value_sq generator_cubic,value_constant,
      Int.cast_one]
    have he : value generator h=(H v)^2 := H_square v
    rw [he,xa,yn,←hit]
    ring
  have first : (test w (old a.val)).norm=0 := by
    by_contra hn
    exact value_ne_of_norm generator_cubic hn (residual_zero _ _ one)
  have nonident : sq x≠yi := by
    intro e
    rw [e] at ratio
    have t := mul_right_cancel₀ pos
      (show b^2*value generator yi=1*value generator yi by simpa using ratio.symm)
    exact nonunit t
  have skip : ¬(i.val≤j.val ∨ a.val=c.val) := by
    rintro (less|e)
    · omega
    · exact distinct (congrArg oldLength e)
  have checked := pinChecked v i j a c
  change (if decide (i.val≤j.val ∨ a.val=c.val) then true
    else if decide ((test w (old a.val)).norm≠0) then true
    else if decide (sq x=yi) then true
    else !v && ratioWitness (sq x) yi &&
      ((List.range 8).all fun s => decide (s=i.val ∨ s=j.val) ||
        oldList.all fun l => decide ((test (vertex s) l).norm≠0)))=true at checked
  simp only [skip,decide_false,first,ne_self,nonident,Bool.false_eq_true,ite_false] at checked
  obtain ⟨pair,third⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨phase,wr⟩ := Bool.and_eq_true_iff.mp pair
  have ve : v=false := by cases v <;> simp_all
  obtain ⟨u,hu,qu⟩ := List.any_eq_true.mp wr
  obtain ⟨k,hk,qk⟩ := List.any_eq_true.mp qu
  obtain ⟨uk,ev⟩ := of_decide_eq_true qk
  have eval := congrArg (value generator) ev
  rw [value_mul generator_cubic,value_mul generator_cubic,ratio] at eval
  have eq : oldLength u=b^2*oldLength k := by
    apply mul_left_cancel₀ pos
    change value generator yi*value generator (old u)=value generator yi*(b^2*value generator (old k))
    rw [←eval]
    ring
  refine ⟨ve,⟨⟨u,List.mem_range.mp hu⟩,⟨k,List.mem_range.mp hk⟩,
    fun e => uk (congrArg Fin.val e),eq⟩,?_⟩
  intro s l hit
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp third _ (List.mem_range.mpr s.isLt)) with same|none
  · exact of_decide_eq_true same
  · have member : old l.val∈oldList := List.mem_map.mpr ⟨l.val,List.mem_range.mpr l.isLt,rfl⟩
    have nonzero := of_decide_eq_true (List.all_eq_true.mp none _ member)
    apply False.elim
    apply value_ne_of_norm generator_cubic nonzero
    apply residual_zero
    change 1+b^2-b*H v*value generator (vertex s.val)=value generator (old l.val)
    rw [ve]
    exact hit

#print axioms H_square
#print axioms two

end Erdos132.RegularFourteenPinSound
