import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.TowerField
import FleetResearch.W23.A401119.TowerReciprocal
import Mathlib

namespace MathFleet.W23.A401119

section



theorem direction_vertices_trace {K : Type*} [Field K] [CharP K 2] {m : ℕ} {u v : K}
    (hu : u^(2^m)=u+1) (hv : v^(2^m)=v+1) (k : Fin 4) :
    (directionVertices u v k)^(2^m)=directionVertices u v k+1 := by
  have rise (x : K) (e : x^(2^m)=x+1) : (x+1)^(2^m)=x+1+1 := by rw [add_pow_char_pow,one_pow,e]
  fin_cases k <;> first | exact hu | exact rise u hu | exact hv | exact rise v hv

theorem direction_trace_matching_embedding {J I : Type*} {m d : ℕ} (hm : 0< m)
    (rest : ∀ a : GaloisField 2 (m+m), a^(2^m)=a → a^d=a⁻¹)
    (inj : Function.Injective (fun a : GaloisField 2 (m+m)=>a^d))
    (hδ : OMA.S_oeis_a401119.diffUnif (m+m) d≤4)
    (f : J→GaloisField 2 (m+m)) (u v : I→GaloisField 2 (m+m))
    (ft : ∀ j, (f j)^(2^m)=f j+1) (ut : ∀ i, (u i)^(2^m)=u i+1)
    (vt : ∀ i, (v i)^(2^m)=v i+1)
    (labels : Function.Injective (Sum.elim (fun j=>directionNorm (f j))
      (fun a : I×Bool=>if a.2 then directionNorm (v a.1) else directionNorm (u a.1))))
    (fixed : ∀ j, directionNorm (directionSigma d (f j))=directionNorm (f j))
    (matched : ∀ i, directionDelta d (u i)=directionDelta d (v i)) :
    Nonempty ((J⊕(I×Fin 3)) ↪ ↥(directionTraceSet m)) := by
  let K:=GaloisField 2 (m+m)
  let V : I×Fin 4→K:=fun p=>directionVertices (u p.1) (v p.1) p.2
  let X:=directionRectangleInput V
  let E : I×Fin 3→K:=fun p=>directionRow d (u p.1) (v p.1) p.2
  let H : J→K:=fun j=>directionDelta d (f j)
  have units (j : J) : H j≠0 := by
    intro e
    exact direction_out_nonzero_of_injective inj (f j) ((add_comm _ _).trans e)
  have reci (j : J) : (H j)⁻¹=directionNorm (f j) :=
    direction_fixed_output_reciprocal (ft j) (units j) rest (fixed j)
  have hi : Function.Injective H := by
    intro i j e
    have he : (Sum.inl i : J⊕(I×Bool))=Sum.inl j := by
      apply labels
      exact (reci i).symm.trans ((congrArg (fun a : K=>a⁻¹) e).trans (reci j))
    exact Sum.inl.inj he
  have vi : Function.Injective V := by
    apply direction_vertices_injective
    intro i j e
    have he : (Sum.inr i : J⊕(I×Bool))=Sum.inr j := labels e
    exact Sum.inr.inj he
  have tr (i : I×Fin 4) : (V i)^(2^m)=V i+1 := direction_vertices_trace (ut i.1) (vt i.1) _
  have ne (p : (I×Fin 3)×Bool) : V (directionLeftID p)≠V (directionRightID p) :=
    fun eq=>direction_edge_code_distinct _ _ (congrArg Prod.snd (vi eq))
  have code (p : (I×Fin 3)×Bool) :
      directionSecant d (V (directionLeftID p)) (V (directionRightID p))=E p.1 :=
    direction_rectangle_outputs (matched _) _ _
  have out (p : (I×Fin 3)×Bool) : (X p+1)^d+(X p)^d=E p.1 :=
    (direction_derivative_of_restriction rest (tr _) (tr _) (ne p)).trans (code p)
  have nf (p : (I×Fin 3)×Bool) : (X p)^(2^m)≠X p := direction_normalized_input_nonfixed (tr _) (tr _) (ne p)
  have ef (i : I×Fin 3) : (E i)^(2^m)=E i := by
    let p:=(i,false)
    have equal : directionDelta d (V (directionLeftID p))=directionDelta d (V (directionRightID p)) :=
      (direction_vertices_common_delta (matched i.1) _).trans (direction_vertices_common_delta (matched i.1) _).symm
    have source:= (direction_secant_fixed_iff (tr _) (tr _) (ne p)).mpr equal
    exact ((congrArg (fun z : K=>z^(2^m)) (code p)).symm.trans source).trans (code p)
  have apart (j : J) (p : (I×Fin 3)×Bool) : X p≠f j ∧ X p≠f j+1 := by
    apply direction_fixed_separate_from_rectangle V tr _ (ft j) _ p
    intro i
    have sep : directionNorm (V i)≠directionNorm (f j) := by
      intro eq
      have he : (Sum.inr (i.1,directionSideIndex i.2) : J⊕(I×Bool))=Sum.inl j := by
        apply labels
        exact (direction_vertices_norm (u i.1) (v i.1) i.2).symm.trans eq
      cases he
    refine ⟨fun eq=>sep (congrArg directionNorm eq),?_⟩
    intro eq
    exact sep ((congrArg directionNorm eq).trans (direction_norm_translate _))
  have frm (j : J) : (H j)⁻¹∈directionTraceSet m := by
    rw [reci]
    exact ⟨direction_norm_fixed (ft j),direction_norm_trace (ft j)⟩
  exact direction_fixed_matching_injection hm rest inj hδ f H X E hi
    (fun j=>add_comm _ _) frm (direction_rectangle_pair_separated V vi tr) out nf ef apart

theorem direction_action_matching_embedding {J I : Type*} {m d : ℕ} (hm : 0< m)
    (rest : ∀ a : GaloisField 2 (m+m), a^(2^m)=a → a^d=a⁻¹)
    (inj : Function.Injective (fun a : GaloisField 2 (m+m)=>a^d))
    (square : (∀ a : GaloisField 2 (m+m), (a^d)^d=a) ∨ (∀ a : GaloisField 2 (m+m), (a^d)^d=a^(2^m)))
    (hδ : OMA.S_oeis_a401119.diffUnif (m+m) d≤4)
    (F : J→↥(directionTraceSet m)) (U V : I→↥(directionTraceSet m))
    (li : Function.Injective (Sum.elim F (fun a : I×Bool=>if a.2 then V a.1 else U a.1)))
    (hF : ∀ j, directionAction hm inj (F j)=F j)
    (hUV : ∀ i, directionAction hm inj (U i)=V i) :
    Nonempty ((J⊕(I×Fin 3)) ↪ ↥(directionTraceSet m)) := by
  let f:=fun j=>directionChoice hm (F j)
  let u:=fun i=>directionChoice hm (U i)
  let v:=fun i=>directionChoice hm (V i)
  have ft (j : J) := (directionChoice_spec hm (F j)).1
  have ut (i : I) := (directionChoice_spec hm (U i)).1
  have vt (i : I) := (directionChoice_spec hm (V i)).1
  have fi (j : J) : directionNorm (directionSigma d (f j))=directionNorm (f j) :=
    (congrArg Subtype.val (hF j)).trans (directionChoice_spec hm (F j)).2.symm
  have pa (i : I) : directionDelta d (u i)=directionDelta d (v i) := by
    have eqn : directionNorm (directionSigma d (u i))=directionNorm (v i) :=
      (congrArg Subtype.val (hUV i)).trans (directionChoice_spec hm (V i)).2.symm
    exact (direction_sigma_delta_of_double (ut i) (direction_delta_ne_zero inj _) rest
      (direction_double_sum square (ut i))).symm.trans (direction_delta_respects_pair eqn)
  have label (j : J⊕(I×Bool)) :
      Sum.elim (fun t=>directionNorm (f t))
        (fun a : I×Bool=>if a.2 then directionNorm (v a.1) else directionNorm (u a.1)) j =
      (Sum.elim F (fun a : I×Bool=>if a.2 then V a.1 else U a.1) j).val := by
    cases j with
    | inl j => exact (directionChoice_spec hm (F j)).2
    | inr a =>
      rcases a with ⟨i,b⟩
      cases b
      · exact (directionChoice_spec hm (U i)).2
      · exact (directionChoice_spec hm (V i)).2
  have sep : Function.Injective (Sum.elim (fun j=>directionNorm (f j))
      (fun a : I×Bool=>if a.2 then directionNorm (v a.1) else directionNorm (u a.1))) := by
    intro i j eq
    apply li
    exact Subtype.ext ((label i).symm.trans (eq.trans (label j)))
  exact direction_trace_matching_embedding hm rest inj hδ f u v ft ut vt sep fi pa

theorem involution_selector_bijection {T : Type*} [Fintype T] (f : T → T)
    (hf : Function.Involutive f) :
    ∃ J I : Finset T, (∀ j : ↥J, f j.val=j.val) ∧
      Function.Bijective (Sum.elim (fun j : ↥J => j.val)
        (fun p : ↥I × Bool => if p.2 then f p.1.val else p.1.val)) := by
  classical
  let rank : T → ℕ := fun x => ((Fintype.equivFin T) x).val
  have hin : Function.Injective rank := fun _ _ h =>
    (Fintype.equivFin T).injective (Fin.ext h)
  let J := Finset.univ.filter (fun x : T => f x=x)
  let I := Finset.univ.filter (fun x : T => rank x < rank (f x))
  have hJ (j : ↥J) : f j.val=j.val := (Finset.mem_filter.mp j.property).2
  have hI (i : ↥I) : rank i.val < rank (f i.val) := (Finset.mem_filter.mp i.property).2
  have hn (i : ↥I) : f i.val≠i.val := by
    intro e
    have h := hI i
    rw [e] at h
    exact (Nat.lt_irrefl _ h)
  have hJL (j : ↥J) (i : ↥I) : j.val≠i.val := by
    intro e
    exact hn i ((congrArg f e.symm).trans ((hJ j).trans e))
  have hJR (j : ↥J) (i : ↥I) : j.val≠f i.val := by
    intro e
    exact hJL j i ((hJ j).symm.trans ((congrArg f e).trans (hf i.val)))
  have hLR (i k : ↥I) : i.val≠f k.val := by
    intro e
    have h : rank (f k.val)< rank k.val := by
      calc
        rank (f k.val) = rank i.val := congrArg rank e.symm
        _ < rank (f i.val) := hI i
        _ = rank k.val := congrArg rank ((congrArg f e).trans (hf k.val))
    exact (Nat.not_lt_of_ge (hI k).le h)
  refine ⟨J,I,hJ,?_,?_⟩
  · rintro (j | ⟨i,b⟩) (k | ⟨l,c⟩) h
    · exact congrArg Sum.inl (Subtype.ext h)
    · cases c
      · exact (hJL j l h).elim
      · exact (hJR j l h).elim
    · cases b
      · exact (hJL k i h.symm).elim
      · exact (hJR k i h.symm).elim
    · cases b <;> cases c
      · have he : i=l := Subtype.ext h
        subst l
        rfl
      · exact (hLR i l h).elim
      · exact (hLR l i h.symm).elim
      · have he : i=l := Subtype.ext (hf.injective h)
        subst l
        rfl
  · intro x
    by_cases hx : f x=x
    · exact ⟨Sum.inl ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩⟩,rfl⟩
    · by_cases hlt : rank x < rank (f x)
      · exact ⟨Sum.inr (⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hlt⟩⟩,false),rfl⟩
      · have hne : rank x≠rank (f x) := fun h => hx (hin h).symm
        have hr : rank (f x)< rank (f (f x)) := by rw [hf x]; omega
        exact ⟨Sum.inr (⟨f x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr⟩⟩,true),hf x⟩

theorem involution_trivial_of_three_label_capacity {T : Type*} [Fintype T] (f : T→T)
    (hf : Function.Involutive f)
    (hcapacity : ∀ J I : Finset T, (∀ j : ↥J, f j.val=j.val) →
      Function.Injective (Sum.elim (fun j : ↥J => j.val)
        (fun p : ↥I × Bool => if p.2 then f p.1.val else p.1.val)) →
      Nonempty ((↥J ⊕ (↥I × Fin 3)) ↪ T)) : ∀ x, f x=x := by
  classical
  obtain ⟨J,I,hJ,hB⟩ := involution_selector_bijection f hf
  obtain ⟨e⟩ := hcapacity J I hJ hB.1
  have h3 := Fintype.card_le_of_injective e e.injective
  have h2 := Fintype.card_congr (Equiv.ofBijective _ hB)
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at h3 h2
  have hz : Fintype.card ↥I=0 := by omega
  intro x
  obtain ⟨j | ⟨i,b⟩,h⟩ := hB.2 x
  · change j.val=x at h
    rw [←h,hJ j]
  · have hp : 0< Fintype.card ↥I := Fintype.card_pos_iff.mpr ⟨i⟩
    omega

theorem directionAction_eq_id {m d : ℕ} (hm : 0 < m)
    (rest : ∀ a : GaloisField 2 (m+m), a^(2^m)=a → a^d=a⁻¹)
    (inj : Function.Injective (fun a : GaloisField 2 (m+m)=>a^d))
    (square : (∀ a : GaloisField 2 (m+m), (a^d)^d=a) ∨ (∀ a : GaloisField 2 (m+m), (a^d)^d=a^(2^m)))
    (hδ : OMA.S_oeis_a401119.diffUnif (m+m) d≤4) :
    ∀ z, directionAction hm inj z=z := by
  classical
  let _ : Fintype ↥(directionTraceSet m):=Fintype.ofFinite _
  apply involution_trivial_of_three_label_capacity _ (directionAction_involutive hm rest inj square)
  intro J I hJ hjoint
  exact direction_action_matching_embedding hm rest inj square hδ
    (fun j : ↥J=>j.val) (fun i : ↥I=>i.val) (fun i : ↥I=>directionAction hm inj i.val)
    hjoint hJ (fun _=>rfl)

theorem direction_circle_unit_generator {m : ℕ} (hm : 0 < m) :
    ∃ a : (GaloisField 2 (m+m))ˣ, orderOf a=2^m+1 := by
  let K:=GaloisField 2 (m+m)
  let q:=2^m
  have qp : 0 < q := Nat.pow_pos (by decide : 0 < (2 : ℕ))
  have hp : 0 < m+m := by omega
  obtain ⟨g,hg⟩:=(isCyclic_iff_exists_orderOf_eq_natCard (α:=Kˣ)).mp inferInstance
  have order : orderOf g=q*q-1 := by rw [hg,Nat.card_units,GaloisField.card 2 (m+m) hp.ne',pow_add]
  have fact : q*q-1=(q+1)*(q-1) := by
    have a : q-1+1=q := Nat.sub_add_cancel qp
    have paired : (q+1)*(q-1)+1=q*q := calc
      _ = q*(q-1)+(q-1+1) := by ring
      _ = q*(q-1)+q := by rw [a]
      _ = q*(q-1+1) := by rw [mul_add,mul_one]
      _ = q*q := by rw [a]
    omega
  refine ⟨g^(orderOf g/(q+1)),orderOf_pow_orderOf_div ?_ ?_⟩
  · rw [hg];exact Nat.card_pos.ne'
  · exact ⟨q-1,order.trans fact⟩

theorem direction_from_circle_generator {K : Type*} [Field K] [CharP K 2] {m : ℕ} {w : K}
    (hw : w^(2^m+1)=1) (hne : w≠1) : ∃ u : K, u^(2^m)=u+1 ∧ (u+1)/u=w := by
  have hw0 : w≠0 := by intro e;rw [e,zero_pow (Nat.succ_ne_zero _)] at hw;exact zero_ne_one hw
  have hf : w^(2^m)=w⁻¹ := by
    apply mul_right_cancel₀ hw0
    rw [←pow_succ,hw,inv_mul_cancel₀ hw0]
  have hd : w+1≠0 := fun e=>hne (CharTwo.add_eq_zero.mp e)
  let u:=(w+1)⁻¹
  have up : u+1=w/(w+1) := calc
    _ = (1+(w+1))/(w+1) := by rw [add_div,div_self hd,one_div]
    _ = _ := by rw [add_comm w 1,←add_assoc,CharTwo.add_self_eq_zero (1:K),zero_add]
  have hi : w⁻¹+1=(w+1)/w := by rw [add_div,div_self hw0,one_div,add_comm]
  refine ⟨u,?_,?_⟩
  · calc
      u^(2^m)=(w⁻¹+1)⁻¹ := by rw [show u=(w+1)⁻¹ from rfl,inv_pow,add_pow_char_pow,one_pow,hf]
      _=u+1 := by rw [hi,inv_div,up]
  · rw [up,show u=(w+1)⁻¹ from rfl]
    simp only [div_eq_mul_inv,inv_inv]
    rw [mul_assoc,inv_mul_cancel₀ hd,mul_one]

theorem direction_ratio_sigma {K : Type*} [Field K] [CharP K 2] {d m : ℕ}
    {u : K} (hu : u^(2^m)=u+1) (hn : directionDelta d u≠0) :
    (directionSigma d u+1)/directionSigma d u=((u+1)/u)^d := by
  have h0 : u^d≠0 := pow_ne_zero _ (trace_one_coordinate_nonzero m u hu).1
  rw [direction_sigma_plus_one _ hn,directionSigma,div_pow]
  field_simp [hn,h0]

theorem direction_exponent_sign_of_square {m d : ℕ} (hm : 0 < m)
    (rest : ∀ a : GaloisField 2 (m+m), a^(2^m)=a → a^d=a⁻¹)
    (inj : Function.Injective (fun a : GaloisField 2 (m+m)=>a^d))
    (square : (∀ a : GaloisField 2 (m+m), (a^d)^d=a) ∨ (∀ a : GaloisField 2 (m+m), (a^d)^d=a^(2^m)))
    (hδ : OMA.S_oeis_a401119.diffUnif (m+m) d≤4) :
    d%(2^m+1)=1 ∨ d%(2^m+1)=2^m := by
  let K:=GaloisField 2 (m+m)
  let q:=2^m
  have qp : 0 < q := Nat.pow_pos (by decide : 0 < (2 : ℕ))
  obtain ⟨a,ha⟩:=direction_circle_unit_generator hm
  let w:K:=a.val
  have hc : w^(q+1)=1 := by
    have h:=pow_orderOf_eq_one a
    rw [ha] at h
    exact congrArg Units.val h
  have hw : w≠1 := by
    intro e
    have he : a=1 := Units.ext e
    rw [he,orderOf_one] at ha
    change 1=q+1 at ha
    omega
  obtain ⟨u,hu,ratio⟩:=direction_from_circle_generator (m:=m) hc hw
  have δ0:=direction_delta_ne_zero inj u
  have eq:=directionAction_eq_id hm rest inj square hδ (directionPoint u hu)
  have trig : directionNorm (directionSigma d u)=directionNorm u := by
    rw [directionAction_at] at eq
    exact congrArg Subtype.val eq
  have pow : w^d=w ∨ w^d=w⁻¹ := by
    have r:=direction_ratio_sigma hu δ0
    rw [ratio] at r
    rcases direction_norm_pair_iff.mp trig with fixed|conj
    · left
      rw [fixed,ratio] at r
      exact r.symm
    · right
      rw [conj,CharTwo.add_cancel_right,←inv_div,ratio] at r
      exact r.symm
  rcases pow with e|e
  · left
    have ueq : a^d=a^1 := Units.ext (show w^d=w^1 by rw [pow_one];exact e)
    have ar:=pow_eq_pow_iff_modEq.mp ueq
    rw [ha] at ar
    change d%(q+1)=1%(q+1) at ar
    rwa [Nat.mod_eq_of_lt (by omega : 1 < q+1)] at ar
  · right
    have hf : w^q=w⁻¹ := by
      apply mul_right_cancel₀ a.ne_zero
      rw [←pow_succ,hc,inv_mul_cancel₀ a.ne_zero]
    have ueq : a^d=a^q := Units.ext (e.trans hf.symm)
    have ar:=pow_eq_pow_iff_modEq.mp ueq
    rw [ha] at ar
    change d%(q+1)=q%(q+1) at ar
    rwa [Nat.mod_eq_of_lt (by omega : q < q+1)] at ar

theorem direction_pow_period_reduce {K : Type*} [Field K] {x : K} {N : ℕ} (hp : x^N=1) (a : ℕ) :
    x^a=x^(a%N) := calc
  _ = x^(a%N+N*(a/N)) := congrArg (fun i : ℕ=>x^i) (Nat.mod_add_div a N).symm
  _ = _ := by rw [pow_add,pow_mul,hp,one_pow,mul_one]

theorem direction_full_modEq_power {n a b : ℕ} (hn : n≠0) (ha : a≠0) (hb : b≠0)
    (hc : Nat.ModEq (2^n-1) a b) (x : GaloisField 2 n) : x^a=x^b := by
  classical
  by_cases hz : x=0
  · rw [hz,zero_pow ha,zero_pow hb]
  let _ : Fintype (GaloisField 2 n):=Fintype.ofFinite _
  have hp : x^(2^n-1)=1 := by
    simpa only [←Nat.card_eq_fintype_card,GaloisField.card 2 n hn] using
      FiniteField.pow_card_sub_one_eq_one x hz
  exact (direction_pow_period_reduce hp a).trans
    ((congrArg (fun i : ℕ=>x^i) hc).trans (direction_pow_period_reduce hp b).symm)

theorem direction_pow_injective_of_square {K : Type*} [Field K] [CharP K 2] {d m : ℕ}
    (sq : (∀ x : K, (x^d)^d=x) ∨ (∀ x : K, (x^d)^d=x^(2^m))) :
    Function.Injective (fun x : K=>x^d) := by
  intro x y e
  have he:=congrArg (fun t : K=>t^d) e
  change (x^d)^d=(y^d)^d at he
  rcases sq with id|fr
  · rwa [id,id] at he
  · rw [fr,fr] at he
    have zero : (x+y)^(2^m)=0 := by rw [add_pow_char_pow,he,CharTwo.add_self_eq_zero]
    exact CharTwo.add_eq_zero.mp (eq_zero_of_pow_eq_zero zero)

theorem direction_subfield_inverse_of_residue {K : Type*} [Field K] {m d : ℕ} (hm : 2≤ m)
    (hn : d%(2^m-1)=2^m-2) (x : K) (hx : x^(2^m)=x) : x^d=x⁻¹ := by
  let q:=2^m
  have hq : 4≤ q := Nat.pow_le_pow_right (by decide : 0 < 2) hm
  change d%(q-1)=q-2 at hn
  have hd : d≠0 := by intro e;rw [e,Nat.zero_mod] at hn;omega
  by_cases hz : x=0
  · rw [hz,zero_pow hd,inv_zero]
  have hp : x^(q-1)=1 := by
    apply mul_right_cancel₀ hz
    rw [one_mul,←pow_succ,show q-1+1=q by omega]
    exact hx
  rw [direction_pow_period_reduce hp d,hn]
  apply mul_right_cancel₀ hz
  rw [←pow_succ,show q-2+1=q-1 by omega,hp,inv_mul_cancel₀ hz]

theorem direction_normalized_modular_sign {m d : ℕ} (hm : 2≤ m)
    (hn : d%(2^m-1)=2^m-2)
    (hs : Nat.ModEq (2^(2*m)-1) (d^2) 1 ∨ Nat.ModEq (2^(2*m)-1) (d^2) (2^m))
    (hδ : OMA.S_oeis_a401119.diffUnif (2*m) d≤4) :
    d%(2^m+1)=1 ∨ d%(2^m+1)=2^m := by
  have hq : 4≤(2:ℕ)^m := Nat.pow_le_pow_right (by decide : 0 < 2) hm
  have hd : d≠0 := by intro e;rw [e,Nat.zero_mod] at hn;omega
  have hh : 2*m=m+m := by omega
  rw [hh] at hs hδ
  have sq : (∀ a : GaloisField 2 (m+m), (a^d)^d=a) ∨
      (∀ a : GaloisField 2 (m+m), (a^d)^d=a^(2^m)) := by
    rcases hs with one|frobenius
    · left
      intro a
      have e:=direction_full_modEq_power (by omega : m+m≠0) (pow_ne_zero 2 hd) (by decide : 1≠0) one a
      simpa only [pow_one,pow_two d,pow_mul] using e
    · right
      intro a
      have e:=direction_full_modEq_power (by omega : m+m≠0) (pow_ne_zero 2 hd)
        (pow_ne_zero m (by decide : (2:ℕ)≠0)) frobenius a
      simpa only [pow_two d,pow_mul] using e
  exact direction_exponent_sign_of_square (by omega) (direction_subfield_inverse_of_residue hm hn)
    (direction_pow_injective_of_square sq) sq hδ

end

section

variable {K : Type*} [Field K]

theorem diffUnif_le_card (n d : ℕ) :
    OMA.S_oeis_a401119.diffUnif n d ≤ Nat.card (GaloisField 2 n) := by
  unfold OMA.S_oeis_a401119.diffUnif
  refine csSup_le ?_ ?_
  · exact ⟨Set.ncard {x : GaloisField 2 n | (x + 1) ^ d + x ^ d = 0},
      1, one_ne_zero, 0, rfl⟩
  · rintro m ⟨a, ha, b, rfl⟩
    exact Set.ncard_le_card _

theorem diffUnif_le_pow (n d : ℕ) (hn : n ≠ 0) :
    OMA.S_oeis_a401119.diffUnif n d ≤ 2 ^ n := by
  rw [← GaloisField.card 2 n hn]
  exact diffUnif_le_card n d

end

section

open OMA.S_oeis_a401119

theorem diffUnif_linear (t : ℕ) (ht : t ≠ 0) :
    diffUnif t 1 = 2 ^ t := by
  apply le_antisymm (diffUnif_le_pow t 1 ht)
  have hset : differenceFiber 1 (1 : GaloisField 2 t) 1 = Set.univ := by
    ext x
    change ((x + 1) ^ 1 + x ^ 1 = 1) ↔ x ∈ Set.univ
    simp only [pow_one, Set.mem_univ, iff_true]
    rw [add_right_comm, CharTwo.add_self_eq_zero, zero_add]
  have h := ncard_differenceFiber_le_diffUnif t 1 (1 : GaloisField 2 t) 1 one_ne_zero
  rwa [hset, Set.ncard_univ, GaloisField.card 2 t ht] at h

theorem diffUnif_frobenius_exponent (t j : ℕ) (ht : t ≠ 0) :
    diffUnif t (2 ^ j) = 2 ^ t := by
  have h := diffUnif_frobenius t 1 j
  simpa only [Nat.mul_one, diffUnif_linear t ht] using h

theorem differenceFiber_map_le {K L : Type*} [Field K] [Field L] [Finite L]
    (f : K →+* L) (d : ℕ) (a b : K) :
    (differenceFiber d a b).ncard ≤ (differenceFiber d (f a) (f b)).ncard := by
  apply Set.ncard_le_ncard_of_injOn f
  · intro x hx
    change (f x + f a) ^ d + f x ^ d = f b
    have h : (x + a) ^ d + x ^ d = b := hx
    simpa only [map_add, map_pow] using congrArg f h
  · exact f.injective.injOn

theorem galoisField_subfield_embeds {t n : ℕ} (ht : t ≠ 0) (hn : n ≠ 0)
    (hdiv : t ∣ n) :
    Nonempty (GaloisField 2 t →ₐ[ZMod 2] GaloisField 2 n) := by
  apply FiniteField.nonempty_algHom_of_finrank_dvd
  rw [GaloisField.finrank 2 ht, GaloisField.finrank 2 hn]
  exact hdiv

theorem diffUnif_subfield_le {t n : ℕ} (ht : t ≠ 0) (hn : n ≠ 0)
    (hdiv : t ∣ n) (d : ℕ) :
    diffUnif t d ≤ diffUnif n d := by
  obtain ⟨f⟩ := galoisField_subfield_embeds ht hn hdiv
  apply csSup_le
  · exact ⟨(differenceFiber d (1 : GaloisField 2 t) 0).ncard,
      1, one_ne_zero, 0, rfl⟩
  · rintro m ⟨a, ha, b, rfl⟩
    calc
      (differenceFiber d a b).ncard ≤ (differenceFiber d (f a) (f b)).ncard :=
        differenceFiber_map_le f.toRingHom d a b
      _ ≤ diffUnif n d :=
        ncard_differenceFiber_le_diffUnif n d (f a) (f b) ((map_ne_zero f).mpr ha)

theorem diffUnif_subfield_mod_le {t n : ℕ} (ht : t ≠ 0) (hn : n ≠ 0)
    (hdiv : t ∣ n) (d : ℕ) (hd : d ≠ 0) (hr : d % (2 ^ t - 1) ≠ 0) :
    diffUnif t (d % (2 ^ t - 1)) ≤ diffUnif n d := by
  rw [← diffUnif_mod t d ht hd hr]
  exact diffUnif_subfield_le ht hn hdiv d

theorem frobenius_subfield_obstruction {t n d j : ℕ} (ht : t ≠ 0) (hn : n ≠ 0)
    (hdiv : t ∣ n) (hd : d ≠ 0) (hr : d % (2 ^ t - 1) = 2 ^ j) :
    2 ^ t ≤ diffUnif n d := by
  have hp : 2 ^ j ≠ 0 := pow_ne_zero j (by decide)
  have h := diffUnif_subfield_mod_le ht hn hdiv d hd (hr.symm ▸ hp)
  rwa [hr, diffUnif_frobenius_exponent t j ht] at h

theorem halve_odd_rotation_index {m : ℕ} (hm : 0 < m) (ho : Odd m) (k : ℕ) :
    ∃ j < m, (2*j)%m=k%m := by
  obtain ⟨s,hs⟩:=ho
  let i:=k%m
  have hi : i < m:=Nat.mod_lt _ hm
  change ∃ j < m, (2*j)%m=i
  by_cases h : i%2=0
  · refine ⟨i/2,by omega,?_⟩
    rw [show 2*(i/2)=i by omega,Nat.mod_eq_of_lt hi]
  · refine ⟨(i+m)/2,by omega,?_⟩
    rw [show 2*((i+m)/2)=i+m by omega,Nat.add_mod_right,Nat.mod_eq_of_lt hi]

theorem power_lt_modulus {n k : ℕ} (hn : 2 ≤ n) (hk : k < n) :
    2 ^ k < 2 ^ n - 1 := by
  have hfour : 4 ≤ 2 ^ n := by
    simpa using (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hn)
  by_cases hk0 : k = 0
  · subst k
    simp only [pow_zero]
    omega
  · have htwo : 2 ≤ 2 ^ k := by
      simpa using (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
        (show 1 ≤ k by omega))
    have hstep : 2 ^ (k + 1) ≤ 2 ^ n :=
      Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega)
    rw [pow_succ] at hstep
    omega

theorem inverse_rotation_realizes_complement {n k : ℕ} (hn : 2 ≤ n) (hk : k < n) :
    2^n-1-2^k ∈ orbit n (2^n-2) := by
  refine Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr hk,?_⟩
  have hplt:=power_lt_modulus hn hk
  have hppos : 0 < (2:ℕ)^k:=by positivity
  have hqpos : 0 < (2:ℕ)^n:=by positivity
  have hd : 2^k*(2^n-2)=(2^k-1)*(2^n-1)+(2^n-1-2^k) := by
    have hp : 2^k-1+1=2^k := by omega
    have hq : 2^n-2+1=2^n-1 := by omega
    have ht : 2^n-1-2^k+2^k=2^n-1 := by omega
    nlinarith
  change (2^k*(2^n-2))%(2^n-1)=_
  rw [hd]
  simp only [Nat.add_mod,Nat.mul_mod,Nat.mod_self,Nat.mul_zero,Nat.zero_mod,zero_add,Nat.mod_mod]
  exact Nat.mod_eq_of_lt (by omega)

theorem mersenne_one_lt {n : ℕ} (hn : 2 ≤ n) : 1 < 2 ^ n - 1 := by
  have hq : 4 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 0 < 2) hn
  omega

theorem mersenne_orbit_member_lt {n d e : ℕ} (hn : 2 ≤ n) (he : e ∈ orbit n d) :
    e < 2 ^ n - 1 := by
  rcases Finset.mem_image.mp he with ⟨t, _ht, rfl⟩
  have hm := mersenne_one_lt hn
  exact Nat.mod_lt _ (by omega)

noncomputable def mersenneInverse (n d : ℕ) : ℕ :=
  ((d : ZMod (2 ^ n - 1))⁻¹).val

def onlyOrdinaryReciprocalFixed (n : ℕ) : Prop :=
  ∀ d∈(Finset.Icc 1 (2^n-2)).filter
    (fun j => Nat.gcd j (2^n-1)=1 ∧ diffUnif n j=4),
    orbit n d=orbit n (mersenneInverse n d) → orbit n d=orbit n (2^n-2)

theorem orbit_mod_base (n d : ℕ) :
    orbit n (d % (2 ^ n - 1)) = orbit n d := by
  simp only [orbit, Nat.mul_mod, Nat.mod_mod]

theorem power_index_remainder (n d k : ℕ) :
    (2 ^ k * d) % (2 ^ n - 1) =
      (2 ^ (k % n) * d) % (2 ^ n - 1) := by
  have hpow : Nat.ModEq (2 ^ n - 1) (2 ^ (n * (k / n))) 1 := by
    simpa only [pow_mul, one_pow] using (power_period n).pow (k / n)
  have hsplit : (2 : ℕ) ^ k = 2 ^ (k % n) * 2 ^ (n * (k / n)) := by
    rw [← pow_add, Nat.mod_add_div]
  have hbase : Nat.ModEq (2 ^ n - 1) (2 ^ k) (2 ^ (k % n)) := by
    rw [hsplit]
    simpa only [mul_one] using hpow.mul_left (2 ^ (k % n))
  exact hbase.mul_right d

theorem shift_comp (n d i j : ℕ) :
    (2 ^ i * ((2 ^ j * d) % (2 ^ n - 1))) % (2 ^ n - 1) =
      (2 ^ (i + j) * d) % (2 ^ n - 1) := by
  simp only [pow_add, Nat.mul_assoc, Nat.mul_mod, Nat.mod_mod]

theorem orbit_subset_of_mem {n d e : ℕ} (hn : 0 < n)
    (he : e ∈ orbit n d) :
    orbit n e ⊆ orbit n d := by
  rcases Finset.mem_image.mp he with ⟨j, hj, rfl⟩
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
  apply Finset.mem_image.mpr
  refine ⟨(k + j) % n, Finset.mem_range.mpr (Nat.mod_lt _ hn), ?_⟩
  exact (power_index_remainder n d (k + j)).symm.trans (shift_comp n d k j).symm

theorem orbit_eq_of_mem {n d e : ℕ} (hn : 0 < n)
    (he : e ∈ orbit n d) :
    orbit n e = orbit n d := by
  have hforward := orbit_subset_of_mem hn he
  apply Finset.Subset.antisymm hforward
  rcases Finset.mem_image.mp he with ⟨j, hj, rfl⟩
  have hjlt : j < n := Finset.mem_range.mp hj
  have hback : d % (2 ^ n - 1) ∈ orbit n ((2 ^ j * d) % (2 ^ n - 1)) := by
    apply Finset.mem_image.mpr
    refine ⟨(n - j) % n, Finset.mem_range.mpr (Nat.mod_lt _ hn), ?_⟩
    calc
      (2 ^ ((n - j) % n) * ((2 ^ j * d) % (2 ^ n - 1))) % (2 ^ n - 1) =
          (2 ^ (n - j) * ((2 ^ j * d) % (2 ^ n - 1))) % (2 ^ n - 1) :=
        (power_index_remainder n ((2 ^ j * d) % (2 ^ n - 1)) (n - j)).symm
      _ = (2 ^ ((n - j) + j) * d) % (2 ^ n - 1) :=
        shift_comp n d (n - j) j
      _ = (2 ^ n * d) % (2 ^ n - 1) := by
        rw [Nat.sub_add_cancel (Nat.le_of_lt hjlt)]
      _ = d % (2 ^ n - 1) := by
        simpa only [Nat.ModEq, one_mul] using (power_period n).mul_right d
  simpa only [orbit_mod_base] using orbit_subset_of_mem hn hback

theorem parity_double_modulus (m : ℕ) :
    2^(2*m)-1 = (2^m-1)*(2^m+1) := by
  have hq : 0 < (2:ℕ)^m := by positivity
  have ha : 2^m-1+1 = 2^m := by omega
  have hh : (2^m-1)*(2^m+1)+1 = 2^m*2^m := by
    calc
      _ = (2^m-1+1)*(2^m-1+1) := by
        rw [show 2^m+1=(2^m-1)+2 by omega]
        ring
      _ = _ := by rw [ha]
  rw [show 2*m=m+m by omega, pow_add]
  omega

theorem parity_normalized_member {m d : ℕ} (hm : 2≤ m)
    (hproj : orbit m (d%(2^m-1)) = orbit m (2^m-2)) :
    ∃ e ∈ orbit (2*m) d, e%(2^m-1)=2^m-2 := by
  have hq : 4≤(2:ℕ)^m := Nat.pow_le_pow_right (by decide : 0<2) hm
  have him : 2^m-2 ∈ orbit m (d%(2^m-1)) := by
    rw [hproj]
    apply Finset.mem_image.mpr
    refine ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
    simp only [pow_zero, one_mul, Nat.mod_eq_of_lt (by omega : 2^m-2<2^m-1)]
  obtain ⟨k,hk,hr⟩ := Finset.mem_image.mp him
  have hdiv : 2^m-1 ∣ 2^(2*m)-1 := by
    rw [parity_double_modulus]
    exact dvd_mul_right _ _
  refine ⟨(2^k*d)%(2^(2*m)-1), Finset.mem_image.mpr
    ⟨k, Finset.mem_range.mpr (by have h := Finset.mem_range.mp hk; omega), rfl⟩, ?_⟩
  rw [Nat.mod_mod_of_dvd _ hdiv]
  simpa only [Nat.mul_mod, Nat.mod_mod] using hr

theorem parity_minus_one_dvd {m d : ℕ} (hm : 2≤ m) (hnorm : d%(2^m-1)=2^m-2) :
    2^m-1 ∣ d+1 := by
  have hq : 4≤(2:ℕ)^m := Nat.pow_le_pow_right (by decide : 0<2) hm
  apply Nat.dvd_of_mod_eq_zero
  rw [Nat.add_mod, hnorm, Nat.mod_eq_of_lt (by omega : 1<2^m-1),
    show 2^m-2+1=2^m-1 by omega, Nat.mod_self]

theorem parity_normalized_square_one {m d : ℕ} (hm : 2≤ m) (hnorm : d%(2^m-1)=2^m-2) :
    Nat.ModEq (2^m-1) (d*d) 1 := by
  have hd := (parity_minus_one_dvd hm hnorm).modEq_zero_nat
  have hz : (d : ZMod (2^m-1)) + 1 = 0 := by
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_zero] using
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr hd
  have hdneg : (d : ZMod (2^m-1)) = -1 := by linear_combination hz
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  simp [hdneg]

theorem parity_power_index_dvd {m k : ℕ} (hm : 2≤ m)
    (h : Nat.ModEq (2^m-1) (2^k) 1) : m ∣ k := by
  have ht : k%m< m := Nat.mod_lt _ (by omega)
  have hl : 1<2^m-1 := mersenne_one_lt hm
  have hrem : 2^(k%m)%(2^m-1) = 1 := by
    calc
      _ = 2^k%(2^m-1) := by simpa only [mul_one] using (power_index_remainder m 1 k).symm
      _ = 1 := Eq.trans h (Nat.mod_eq_of_lt hl)
  have he : 2^(k%m) = (2:ℕ)^0 :=
    (Nat.mod_eq_of_lt (power_lt_modulus hm ht)).symm.trans hrem
  exact Nat.dvd_of_mod_eq_zero (Nat.pow_right_injective (by decide : 2≤(2:ℕ)) he)

theorem mersenne_inverse_spec {n d : ℕ} (hd : Nat.gcd d (2 ^ n - 1) = 1) :
    Nat.ModEq (2 ^ n - 1) (d * mersenneInverse n d) 1 := by
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [Nat.cast_mul, Nat.cast_one]
  exact ZMod.mul_val_inv hd

theorem parity_self_orbit_square_power {n d : ℕ} (hn : 0< n) (hd : Nat.gcd d (2^n-1)=1)
    (hs : orbit n d = orbit n (mersenneInverse n d)) :
    ∃ k< n, Nat.ModEq (2^n-1) (d*d) (2^k) := by
  have hself : d%(2^n-1) ∈ orbit n d := by
    apply Finset.mem_image.mpr
    exact ⟨0, Finset.mem_range.mpr hn, by simp⟩
  rw [hs] at hself
  obtain ⟨k,hk,hh⟩ := Finset.mem_image.mp hself
  have hv : Nat.ModEq (2^n-1) (2^k*mersenneInverse n d) d := hh
  have hp := hv.symm.mul_right d
  rw [show 2^k*mersenneInverse n d*d = 2^k*(d*mersenneInverse n d) by ring] at hp
  exact ⟨k, Finset.mem_range.mp hk, hp.trans (by
    simpa only [mul_one] using (mersenne_inverse_spec hd).mul_left (2^k))⟩

theorem parity_normalized_self_square {m d : ℕ} (hm : 2≤ m)
    (hnorm : d%(2^m-1)=2^m-2) (hd : Nat.gcd d (2^(2*m)-1)=1)
    (hs : orbit (2*m) d = orbit (2*m) (mersenneInverse (2*m) d)) :
    Nat.ModEq (2^(2*m)-1) (d^2) 1 ∨ Nat.ModEq (2^(2*m)-1) (d^2) (2^m) := by
  obtain ⟨k,hk,hp⟩ := parity_self_orbit_square_power (by omega : 0<2*m) hd hs
  have hdiv : 2^m-1 ∣ 2^(2*m)-1 := by
    rw [parity_double_modulus]
    exact dvd_mul_right _ _
  have hsmall := (hp.of_dvd hdiv).symm.trans (parity_normalized_square_one hm hnorm)
  have hkm := parity_power_index_dvd hm hsmall
  obtain ⟨u,hu⟩ := hkm
  have hu2 : u<2 := by
    by_contra! h
    have hle := Nat.mul_le_mul_left m h
    rw [← hu] at hle
    omega
  rcases (show u=0 ∨ u=1 by omega) with h | h
  · left
    simpa only [pow_two, hu, h, mul_zero, pow_zero] using hp
  · right
    simpa only [pow_two, hu, h, mul_one] using hp

theorem mersenne_inverse_eq_of_modEq {n d e : ℕ} (he : e < 2 ^ n - 1)
    (h : Nat.ModEq (2 ^ n - 1) (d * e) 1) : mersenneInverse n d = e := by
  have hcast : (d : ZMod (2 ^ n - 1)) * (e : ZMod (2 ^ n - 1)) = 1 := by
    simpa only [Nat.cast_mul, Nat.cast_one] using
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
  have hi := ZMod.inv_eq_of_mul_eq_one _ _ _ hcast
  exact (congrArg ZMod.val hi).trans (ZMod.val_natCast_of_lt he)

theorem mersenne_inverse_shift {n d t : ℕ} (hn : 2 ≤ n) (ht : t < n)
    (hd : Nat.gcd d (2 ^ n - 1) = 1) :
    mersenneInverse n ((2 ^ t * d) % (2 ^ n - 1)) =
      (2 ^ (n - t) * mersenneInverse n d) % (2 ^ n - 1) := by
  have hm := mersenne_one_lt hn
  apply mersenne_inverse_eq_of_modEq (Nat.mod_lt _ (by omega))
  have hs := (Nat.mod_modEq (2 ^ t * d) (2 ^ n - 1)).mul
    (Nat.mod_modEq (2 ^ (n - t) * mersenneInverse n d) (2 ^ n - 1))
  apply hs.trans
  have he : (2 ^ t * d) * (2 ^ (n - t) * mersenneInverse n d) =
      2 ^ n * (d * mersenneInverse n d) := by
    calc
      _ = 2 ^ (t + (n - t)) * (d * mersenneInverse n d) := by rw [pow_add]; ring
      _ = _ := by rw [show t + (n - t) = n by omega]
  rw [he]
  simpa only [one_mul] using (power_period n).mul (mersenne_inverse_spec hd)

theorem mersenne_inverse_mem_of_mem {n d e : ℕ} (hn : 2 ≤ n)
    (hd : Nat.gcd d (2 ^ n - 1) = 1) (he : e ∈ orbit n d) :
    mersenneInverse n e ∈ orbit n (mersenneInverse n d) := by
  rcases Finset.mem_image.mp he with ⟨t, ht, rfl⟩
  have htlt := Finset.mem_range.mp ht
  apply Finset.mem_image.mpr
  refine ⟨(n - t) % n, Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), ?_⟩
  exact (power_index_remainder n (mersenneInverse n d) (n - t)).symm.trans
    (mersenne_inverse_shift hn htlt hd).symm

theorem parity_self_orbit_invariant {n d e : ℕ} (hn : 2≤ n) (hd : Nat.gcd d (2^n-1)=1)
    (hs : orbit n d = orbit n (mersenneInverse n d)) (he : e ∈ orbit n d) :
    orbit n e = orbit n (mersenneInverse n e) := by
  have hi := mersenne_inverse_mem_of_mem hn hd he
  exact ((orbit_eq_of_mem (by omega) he).trans hs).trans (orbit_eq_of_mem (by omega) hi).symm

theorem parity_inverse_projection_normalized_square {m d : ℕ} (hm : 2≤ m)
    (hd : Nat.gcd d (2^(2*m)-1)=1)
    (hproj : orbit m (d%(2^m-1))=orbit m (2^m-2))
    (hs : orbit (2*m) d=orbit (2*m) (mersenneInverse (2*m) d)) :
    ∃ e∈orbit (2*m) d, e%(2^m-1)=2^m-2 ∧
      (Nat.ModEq (2^(2*m)-1) (e^2) 1 ∨ Nat.ModEq (2^(2*m)-1) (e^2) (2^m)) := by
  obtain ⟨e,he,hn⟩ := parity_normalized_member hm hproj
  exact ⟨e, he, hn, parity_normalized_self_square hm hn
    (orbit_member_coprime (by omega) hd he) (parity_self_orbit_invariant (by omega) hd hs he)⟩

theorem parity_factors_coprime {m : ℕ} (hm : 0< m) :
    Nat.Coprime (2^m-1) (2^m+1) := by
  have hq : 0 < (2:ℕ)^m := by positivity
  rw [show 2^m+1=(2^m-1)+2 by omega, Nat.coprime_self_add_right]
  exact (two_coprime_mersenne hm).symm

theorem parity_normalized_sign_orbit {m d : ℕ} (hm : 2≤ m)
    (hdlt : d < 2^(2*m)-1) (hnorm : d%(2^m-1)=2^m-2)
    (hsign : d%(2^m+1)=1 ∨ d%(2^m+1)=2^m) :
    orbit (2*m) d = orbit (2*m) (2^(2*m)-2) := by
  let q := 2^m
  let M := 2^(2*m)-1
  let E := 2^(2*m)-2
  have hq : 4 ≤ q := Nat.pow_le_pow_right (by decide : 0<2) hm
  have hmpos : 1< M := mersenne_one_lt (by omega)
  have he : E+1=M := by dsimp only [E,M]; omega
  have hlow : q-1∣d+1 := parity_minus_one_dvd hm hnorm
  have hcop : Nat.Coprime (q-1) (q+1) := parity_factors_coprime (by omega)
  have hM : M=(q-1)*(q+1) := parity_double_modulus m
  change d< M at hdlt
  change d%(q+1)=1 ∨ d%(q+1)=q at hsign
  rcases hsign with hplus | hminus
  · have hlowq : q-1∣d+q :=
      Nat.modEq_zero_iff_dvd.mp (((power_period m).add_left d).trans hlow.modEq_zero_nat)
    have hhigh : q+1∣d+q := by
      apply Nat.dvd_of_mod_eq_zero
      rw [Nat.add_mod, hplus, Nat.mod_eq_of_lt (by omega : q< q+1),
        show 1+q=q+1 by omega, Nat.mod_self]
    have hall : M∣d+q := by
      rw [hM]
      exact hcop.mul_dvd_of_dvd_of_dvd hlowq hhigh
    have hi : M∣q*E+q := by
      rw [show q*E+q=q*M by rw [← he]; ring]
      exact dvd_mul_left _ _
    have hmod : Nat.ModEq M (q*E) d :=
      Nat.ModEq.add_right_cancel' q (hi.modEq_zero_nat.trans hall.modEq_zero_nat.symm)
    apply orbit_eq_of_mem (by omega : 0<2*m)
    apply Finset.mem_image.mpr
    refine ⟨m, Finset.mem_range.mpr (by omega), ?_⟩
    exact Eq.trans hmod (Nat.mod_eq_of_lt hdlt)
  · have hhigh : q+1∣d+1 := by
      apply Nat.dvd_of_mod_eq_zero
      rw [Nat.add_mod, hminus, Nat.mod_eq_of_lt (by omega : 1< q+1), Nat.mod_self]
    have hall : M∣d+1 := by
      rw [hM]
      exact hcop.mul_dvd_of_dvd_of_dvd hlow hhigh
    have hle : M≤ d+1 := Nat.le_of_dvd (by omega) hall
    have hde : d=E := by omega
    rw [hde]

theorem parity_prime_square_sign {p d r : ℕ} (hp : p.Prime) (hr : 0< r) (hrp : r< p)
    (h : Nat.ModEq p (d^2) (r^2)) : d%p=r ∨ d%p=p-r := by
  let : Fact p.Prime := ⟨hp⟩
  have he : (d : ZMod p)^2 = (r : ZMod p)^2 := by
    simpa only [Nat.cast_pow] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
  have hprod : ((d : ZMod p)-r)*((d : ZMod p)+r)=0 := by linear_combination he
  rcases mul_eq_zero.mp hprod with hpos | hneg
  · exact Or.inl (Eq.trans ((ZMod.natCast_eq_natCast_iff _ _ _).mp (sub_eq_zero.mp hpos))
      (Nat.mod_eq_of_lt hrp))
  · right
    have hsum : Nat.ModEq p (d+r) 0 := by
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      simpa only [Nat.cast_add, Nat.cast_zero] using hneg
    have hzero : (d%p+r)%p=0 := by
      calc
        _ = (d%p+r%p)%p := by rw [Nat.mod_eq_of_lt hrp]
        _ = (d+r)%p := (Nat.add_mod d r p).symm
        _ = 0 := Eq.trans hsum (Nat.zero_mod _)
    have hl := Nat.mod_lt d hp.pos
    have hge : p≤ d%p+r := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hzero)
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega : d%p+r-p< p)] at hzero
    omega

end

section

open OMA.S_oeis_a401119
open Classical

theorem subfield_mersenne_dvd {t n : ℕ} (h : t ∣ n) : 2^t-1 ∣ 2^n-1 := by
  apply Nat.gcd_eq_left_iff_dvd.mp
  rw [Nat.pow_sub_one_gcd_pow_sub_one, Nat.gcd_eq_left_iff_dvd.mpr h]

end

end MathFleet.W23.A401119
