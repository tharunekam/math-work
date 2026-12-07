import ThreePrimeRawArm
import ThreePrimeMirror

namespace Erdos132.ThreePrimeBalance
variable {K : Type*} [Field K]

private def located (g u : K) : Prop := ∃ i : Fin 80, u=g^i.val

private theorem locate_div {g a b : K} (ord : orderOf g=80)
    (ha : located g a) (hb : located g b) : located g (a/b) := by
  obtain ⟨i,rfl⟩ := ha
  obtain ⟨j,rfl⟩ := hb
  exact ⟨⟨relative i.val j.val,Nat.mod_lt _ (by decide)⟩,(relative_value ord i j).symm⟩

private theorem locate_one (g : K) : located g 1 := ⟨0,(pow_zero g).symm⟩

private theorem locate_other (x : K) (three : (3:K)=0) (fifth : x^4+x^3+x^2+x+1=0)
    (different : x≠1) (q u : K) (hq : located (2+x) q) (q1 : q≠1)
    (caseU : allowed (2+x) u q ∨ 1-q=u) : located (2+x) u := by
  let g := 2+x
  have ord : orderOf g=80 := actual_order x three fifth different
  rcases caseU with (mirror | ⟨B,Q,mem,bu,_⟩) | zero
  · have non : q≠0 := by intro h; simpa [h] using mirror
    have e : u=1/q := (eq_div_iff non).mpr mirror
    rw [e]
    exact locate_div ord (locate_one g) hq
  · exact ⟨⟨B,(exceptional_bounds mem).1⟩,bu⟩
  · obtain ⟨i,iq⟩ := hq
    have i0 : i.val≠0 := by intro z; exact q1 (by simpa [z] using iq)
    have bounds : (List.range 80).all (fun e => e==0 || decide (residueLog e<80)) = true := by
      decide +kernel
    have ok := List.all_eq_true.mp bounds i.val (List.mem_range.mpr i.isLt)
    have bd : residueLog i.val<80 := by simpa [i0] using ok
    refine ⟨⟨residueLog i.val,bd⟩,?_⟩
    calc
      u = 1-q := zero.symm
      _ = 1-value x i.val := by rw [iq,←actual_powers x three fifth i.val i.isLt]
      _ = value x (residueLog i.val) := actual_subtract_from_one x three i
      _ = _ := (actual_powers x three fifth _ bd).symm

/-- A mirror comparison or a vanishing difference for each of the two old rays. -/
def mirrorArm (u v : K) : Prop :=
  ∃ q : K, (u*q=1 ∨ 1-q=u) ∧ (v*q=1 ∨ 1-q=v)

theorem mirror_arm_equation (u v : K) (uv : u≠v) (h : mirrorArm u v) :
    u*v=u-1 ∨ u*v=v-1 := by
  obtain ⟨q,left,right⟩ := h
  rcases left with um | uz <;> rcases right with vm | vz
  · have q0 : q≠0 := by intro e; simpa [e] using um
    exact False.elim (uv (mul_right_cancel₀ q0 (um.trans vm.symm)))
  · left
    linear_combination -u*vz-um
  · right
    linear_combination -v*uz-vm
  · exact False.elim (uv (uz.symm.trans vz))

private theorem no_three_product_equations (f5 : (5:K)≠0) (f7 : (7:K)≠0)
    (r s : K) (r0 : r≠0) (s0 : s≠0) (r1 : r≠1) (s1 : s≠1) (rs : r≠s)
    (one : r*s=r-1 ∨ r*s=s-1)
    (two : (1/r)*(s/r)=1/r-1 ∨ (1/r)*(s/r)=s/r-1)
    (threeArms : (1/s)*(r/s)=1/s-1 ∨ (1/s)*(r/s)=r/s-1) : False := by
  have forms (a b : K) (a0 : a≠0)
      (h : (1/a)*(b/a)=1/a-1 ∨ (1/a)*(b/a)=b/a-1) :
      b=a-a^2 ∨ b*(a-1)=a^2 := by
    rcases h with e | e
    · left
      field_simp [a0] at e
      first | linear_combination e | linear_combination -e
    · right
      field_simp [a0] at e
      first | linear_combination e | linear_combination -e
  have two' := forms r s r0 two
  have third' := forms s r s0 threeArms
  rcases one with last|last
  · exact ThreePrimeMirror.no_three_mirrors f5 f7 r s r0 r1 rs.symm last two' third'
  · exact ThreePrimeMirror.no_three_mirrors f5 f7 s r s0 s1 rs (by simpa only [mul_comm] using last) third' two'


private theorem rebased_distinct (a b : K) (a0 : a≠0) (b1 : b≠1) : 1/a≠b/a := by
  intro equal
  apply b1
  have h := congrArg (fun v : K => v*a) equal
  simpa only [div_mul_cancel₀ _ a0] using h.symm

/-- This branch does not require a primitive fifth root in the field. -/
theorem no_three_mirror_arms (f5 : (5:K)≠0) (f7 : (7:K)≠0)
    (r s : K) (r0 : r≠0) (s0 : s≠0) (r1 : r≠1) (s1 : s≠1) (rs : r≠s)
    (one : mirrorArm r s) (two : mirrorArm (1/r) (s/r)) (third : mirrorArm (1/s) (r/s)) :
    False := no_three_product_equations f5 f7 r s r0 s0 r1 s1 rs
      (mirror_arm_equation _ _ rs one)
      (mirror_arm_equation _ _ (rebased_distinct r s r0 s1) two)
      (mirror_arm_equation _ _ (rebased_distinct s r s0 r1) third)

/-- A raw contact either gives a pure mirror constraint on the old rays or
locates both old residues in the same explicit subgroup of order 80. -/
private theorem dichotomy (x : K) (three : (3:K)=0) (fifth : x^4+x^3+x^2+x+1=0)
    (different : x≠1) (u v : K) (uv : u≠v) (arm : rawArm (2+x) u v) :
    (u*v=u-1 ∨ u*v=v-1) ∨ (located (2+x) u ∧ located (2+x) v) := by
  obtain ⟨q,q1,hu,hv⟩ := arm
  by_cases loc : located (2+x) q
  · right
    exact ⟨locate_other x three fifth different q u loc q1 hu,
      locate_other x three fifth different q v loc q1 hv⟩
  left
  have shrink (b : K) (d : allowed (2+x) b q ∨ 1-q=b) : b*q=1 ∨ 1-q=b := by
    rcases d with (hm | ⟨B,Q,mem,_,hq⟩) | h0
    · exact .inl hm
    · exact False.elim (loc ⟨⟨Q,(exceptional_bounds mem).2⟩,hq⟩)
    · exact .inr h0
  exact mirror_arm_equation u v uv ⟨q,shrink u hu,shrink v hv⟩

/-- Three distinct nonzero old ray residues never support all three
continuations. No subgroup membership or algebraicity of r,s is assumed.
The input field can have arbitrary characteristic-three extension degree. -/
theorem no_three_raw_arms (x : K) (three : (3:K)=0) (fifth : x^4+x^3+x^2+x+1=0)
    (different : x≠1) (r s : K) (r0 : r≠0) (s0 : s≠0)
    (r1 : r≠1) (s1 : s≠1) (rs : r≠s)
    (first : rawArm (2+x) r s)
    (second : rawArm (2+x) (1/r) (s/r))
    (third : rawArm (2+x) (1/s) (r/s)) : False := by
  let g := 2+x
  have ord : orderOf g=80 := actual_order x three fifth different
  have obstruction (lr : located g r) (ls : located g s) : False := by
    obtain ⟨i,e⟩ := lr
    obtain ⟨j,f⟩ := ls
    have hi : i.val≠0 := by intro h; exact r1 (by simpa [h] using e)
    have hj : j.val≠0 := by intro h; exact s1 (by simpa [h] using f)
    have ne : i.val≠j.val := by
      intro same
      exact rs (e.trans ((congrArg (fun n : ℕ => g^n) same).trans f.symm))
    rw [e,f] at first second third
    exact no_chart_triple x three fifth different i j hi hj ne first second third
  have recover (a b : K) (a0 : a≠0) (l : located g (1/a)) (m : located g (b/a)) :
      located g a ∧ located g b := by
    have aa := locate_div ord (locate_one g) l
    have bb := locate_div ord m l
    have aeq : 1/(1/a)=a := by field_simp
    have beq : (b/a)/(1/a)=b := by field_simp [a0]
    exact ⟨aeq ▸ aa,beq ▸ bb⟩
  have get := dichotomy x three fifth different
  have one := (get r s rs first).resolve_right (fun loc => obstruction loc.1 loc.2)
  have two := (get (1/r) (s/r) (rebased_distinct r s r0 s1) second).resolve_right (fun loc => by
    obtain ⟨lr,ls⟩ := recover r s r0 loc.1 loc.2
    exact obstruction lr ls)
  have threeArms := (get (1/s) (r/s) (rebased_distinct s r s0 r1) third).resolve_right (fun loc => by
    obtain ⟨ls,lr⟩ := recover s r s0 loc.1 loc.2
    exact obstruction lr ls)
  have f5 : (5:K)≠0 := by intro h; apply (one_ne_zero : (1:K)≠0); linear_combination 2*three-h
  have f7 : (7:K)≠0 := by intro h; apply (one_ne_zero : (1:K)≠0); linear_combination h-2*three
  exact no_three_product_equations f5 f7 r s r0 s0 r1 s1 rs one two threeArms

end Erdos132.ThreePrimeBalance

#print axioms Erdos132.ThreePrimeBalance.no_three_raw_arms

#print axioms Erdos132.ThreePrimeBalance.no_three_mirror_arms
