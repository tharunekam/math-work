import Regular14PinSound

namespace Erdos132.RegularFourteenRows

open RegularFourteenOffsets RegularFourteenOffsets.Cubic RegularFourteenCoreCounts RegularFourteenPinSound
open scoped Classical

abbrev Index (v : Bool) := Fin (if v then 7 else 8)
noncomputable def O : Finset ℝ := Finset.univ.image (fun i : Fin 7 => oldLength i.val)
noncomputable def P (v : Bool) (b : ℝ) : Finset ℝ := Finset.univ.image (fun i : Index v => spokeLength v b i.val)
noncomputable def coefficientsR (v : Bool) : Finset ℝ :=
  Finset.univ.image (fun i : Index v => H v*value generator (vAt v i.val))

private theorem old_apart : ∀i j : Fin 7,i≠j → (sub (old i.val) (old j.val)).norm≠0 := by decide +kernel
private theorem coeff_apart : ∀v : Bool, ∀i j : Index v,i≠j →
    (sub (vAt v i.val) (vAt v j.val)).norm≠0 := by decide +kernel
private theorem scale_nz : ∀v : Bool,(scale v).norm≠0 := by decide +kernel

theorem H_nonzero (v : Bool) : H v≠0 := by
  intro z
  apply value_ne_of_norm generator_cubic (scale_nz v)
  rw [H_square,z,zero_pow (by decide : (2:ℕ)≠0)]

theorem oCard : O.card=7 := by
  have inj : Function.Injective (fun i : Fin 7 => oldLength i.val) := by
    intro i j eq
    by_contra ne
    exact value_ne_of_norm generator_cubic (old_apart i j ne) (by
      change value generator (sub (old i.val) (old j.val))=0
      rw [value_sub,show value generator (old i.val)=value generator (old j.val) from eq,sub_self])
  unfold O
  rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin]

theorem pCard (v : Bool) {b : ℝ} (bn : b≠0) : (P v b).card=if v then 7 else 8 := by
  have inj : Function.Injective (fun i : Index v => spokeLength v b i.val) := by
    intro i j same
    by_contra ne
    have e : value generator (vAt v i.val)=value generator (vAt v j.val) := by
      apply mul_left_cancel₀ (mul_ne_zero bn (H_nonzero v))
      unfold spokeLength at same
      linear_combination -same
    exact value_ne_of_norm generator_cubic (coeff_apart v i j ne) (by rw [value_sub,e,sub_self])
  unfold P
  rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin]

private theorem unpack {v : Bool} {b d : ℝ} (h : d∈P v b∩O) :
    ∃i : Index v,∃a : Fin 7,spokeLength v b i.val=d ∧ oldLength a.val=d := by
  obtain ⟨p,q⟩ := Finset.mem_inter.mp h
  obtain ⟨i,_,e⟩ := Finset.mem_image.mp p
  obtain ⟨j,_,f⟩ := Finset.mem_image.mp q
  exact ⟨i,j,e,f⟩

theorem two_records {v : Bool} {b d e : ℝ} (nu : b^2≠1) (one : d∈P v b∩O)
    (two : e∈P v b∩O) (ne : d≠e) :
    v=false ∧ (∃u w : Fin 7,u≠w ∧ oldLength u.val=b^2*oldLength w.val) ∧
    ∀f∈P v b∩O,f=d ∨ f=e := by
  obtain ⟨i,a,si,oa⟩ := unpack one
  obtain ⟨j,c,sj,oc⟩ := unpack two
  have ij : i.val≠j.val := fun eq => ne (si.symm.trans ((congrArg (spokeLength v b) eq).trans sj))
  have ac : oldLength a.val≠oldLength c.val := fun eq => ne (oa.symm.trans (eq.trans oc))
  have ai := si.trans oa.symm
  have cj := sj.trans oc.symm
  have result : v=false ∧ (∃u w : Fin 7,u≠w ∧ oldLength u.val=b^2*oldLength w.val) ∧
      (∀s : Fin 8,∀l : Fin 7,spokeLength false b s.val=oldLength l.val →
        s.val=i.val ∨ s.val=j.val) := by
    by_cases ji : j.val<i.val
    · exact RegularFourteenPinSound.two i j a c b ji ac nu ai cj
    · obtain ⟨phase,rat,rest⟩ := RegularFourteenPinSound.two j i c a b (by omega) (Ne.symm ac) nu cj ai
      exact ⟨phase,rat,fun u k h => (rest u k h).symm⟩
  obtain ⟨rfl,ratio,rest⟩ := result
  refine ⟨rfl,ratio,?_⟩
  intro f hf
  obtain ⟨k,l,sk,ol⟩ := unpack hf
  rcases rest k l (sk.trans ol.symm) with same|same
  · exact Or.inl (sk.symm.trans ((congrArg (spokeLength false b) same).trans si))
  · exact Or.inr (sk.symm.trans ((congrArg (spokeLength false b) same).trans sj))

theorem overlap (v : Bool) {b : ℝ} (nu : b^2≠1) :
    (P v b∩O).card≤if v then 1 else 2 := by
  cases v with
  | true =>
    change (P true b∩O).card≤1
    by_contra! many
    obtain ⟨d,hd,e,he,ne⟩ := Finset.one_lt_card.mp many
    exact Bool.noConfusion (two_records nu hd he ne).1
  | false =>
    change (P false b∩O).card≤2
    by_contra! many
    obtain ⟨d,hd,e,he,f,hf,de,df,ef⟩ := Finset.two_lt_card.mp many
    rcases (two_records nu hd he de).2.2 f hf with h|h
    · exact df h.symm
    · exact ef h.symm

/-- Every nonunit noncentral site contributes at least six labels beyond
the primary seven, independently of which symmetry axis contains it. -/
theorem six_new (v : Bool) {b : ℝ} (bn : b≠0) (nu : b^2≠1) : 6≤(P v b\O).card := by
  have a := pCard v bn
  have c := overlap v nu
  have balance := Finset.card_sdiff_add_card_inter (P v b) O
  cases v <;> simp only [Bool.false_eq_true,Bool.true_eq,ite_false,ite_true] at a c <;> omega

#print axioms H_nonzero
#print axioms oCard
#print axioms pCard
#print axioms two_records
#print axioms overlap
#print axioms six_new

end Erdos132.RegularFourteenRows
