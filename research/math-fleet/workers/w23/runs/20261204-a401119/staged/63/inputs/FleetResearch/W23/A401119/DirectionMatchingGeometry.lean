import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.SlopeThreeCore
import FleetResearch.W23.A401119.DirectionBase
import FleetResearch.W23.A401119.DirectionEdgeGeometry
import Mathlib

namespace MathFleet.W23.A401119

section

theorem direction_three_codes_injective {I : Type*} {i j : I} (hne : i≠j) :
    Function.Injective (![(i,false),(i,true),(j,false)] : Fin 3 → I×Bool) := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all

/-- Two disjoint input pairs fill a fiber under the four-bound. If two
row labels have the same output, just three of the four pairs give six
points in a canonical derivative fiber, a contradiction. -/
theorem direction_two_pair_outputs_injective {I : Type*} {n d : ℕ}
    (X : I×Bool→GaloisField 2 n) (B : I→GaloisField 2 n)
    (sep : ∀ i j, X i=X j ∨ X i=X j+1 → i=j)
    (out : ∀ j : I×Bool, (X j+1)^d+(X j)^d=B j.1)
    (hδ : OMA.S_oeis_a401119.diffUnif n d≤4) : Function.Injective B := by
  intro i j e
  by_contra hne
  let c : Fin 3→I×Bool:=![(i,false),(i,true),(j,false)]
  have cinj : Function.Injective c := direction_three_codes_injective hne
  have same (t : Fin 3) : B (c t).1=B i := by
    fin_cases t <;> first | rfl | exact e.symm
  have dis (s t : Fin 3) (h : X (c s)=X (c t) ∨ X (c s)=X (c t)+1) : s=t :=
    cinj (sep _ _ h)
  have der (t : Fin 3) : (X (c t)+1)^d+(X (c t))^d=B i := (out (c t)).trans (same t)
  have bound:=twice_index_card_le_diffUnif (fun t=>X (c t)) (B i) dis der
  rw [Fintype.card_fin] at bound
  omega

theorem direction_two_pairs_avoid_base {n m d : ℕ} (x : Bool→GaloisField 2 n)
    (b z : GaloisField 2 n)
    (hδ : OMA.S_oeis_a401119.diffUnif n d≤4)
    (sep : ∀ i j, x i=x j ∨ x i=x j+1 → i=j)
    (out : ∀ i, (x i+1)^d+(x i)^d=b)
    (nonfixed : ∀ i, (x i)^(2^m)≠x i)
    (zfix : z^(2^m)=z) : (z+1)^d+z^d≠b := by
  intro zout
  have zfix' : (z+1)^(2^m)=z+1 := by rw [add_pow_char_pow,one_pow,zfix]
  let u : Unit ⊕ Bool → GaloisField 2 n:=Sum.elim (fun _=>z) x
  have dis : ∀ i j, u i=u j ∨ u i=u j+1 → i=j := by
    intro i j e
    cases i with
    | inl i =>
      cases j with
      | inl j => exact congrArg Sum.inl (Subsingleton.elim i j)
      | inr j =>
        change z=x j ∨ z=x j+1 at e
        rcases e with e|e
        · exact False.elim (nonfixed j (e ▸ zfix))
        · have ej : x j=z+1 := by rw [e,CharTwo.add_cancel_right]
          exact False.elim (nonfixed j (ej.symm ▸ zfix'))
    | inr i =>
      cases j with
      | inl j =>
        change x i=z ∨ x i=z+1 at e
        rcases e with e|e
        · exact False.elim (nonfixed i (e.symm ▸ zfix))
        · exact False.elim (nonfixed i (e.symm ▸ zfix'))
      | inr j => exact congrArg Sum.inr (sep i j e)
  have allout : ∀ i, (u i+1)^d+(u i)^d=b := by
    intro i
    cases i with
    | inl _ => exact zout
    | inr i => exact out i
  have bound:=twice_index_card_le_diffUnif u b dis allout
  have hc : Fintype.card (Unit ⊕Bool)=3 := by decide
  rw [hc] at bound
  omega

/-- Abstract count after giving each direction match three disjoint rows
and two normalized input pairs per row. Available outputs may be a subtype
having no base pair (or any other injective list of eligible outputs). -/
theorem direction_three_times_matching_le {I C : Type*} [Fintype I] [Fintype C] {n d : ℕ}
    (X : (I×Fin 3)×Bool→GaloisField 2 n) (B : I×Fin 3→GaloisField 2 n)
    (sep : ∀ i j, X i=X j ∨ X i=X j+1 → i=j)
    (out : ∀ j, (X j+1)^d+(X j)^d=B j.1)
    (hδ : OMA.S_oeis_a401119.diffUnif n d≤4)
    (avail : I×Fin 3→C) (decode : C→GaloisField 2 n)
    (hdec : ∀ i, decode (avail i)=B i) :
    3*Fintype.card I≤Fintype.card C := by
  have binj:=direction_two_pair_outputs_injective X B sep out hδ
  have ainj : Function.Injective avail := by
    intro i j he
    exact binj ((hdec i).symm.trans ((congrArg decode he).trans (hdec j)))
  simpa only [Fintype.card_prod,Fintype.card_fin,Nat.mul_comm] using Fintype.card_le_of_injective avail ainj

end

section

/-- A full four-point row excludes any third disjoint increment-one pair,
independently of the relative trace of the extra pair. -/
theorem direction_full_row_avoids_third {n d : ℕ} (x : Bool→GaloisField 2 n)
    (b z : GaloisField 2 n)
    (hδ : OMA.S_oeis_a401119.diffUnif n d≤4)
    (sep : ∀ i j, x i=x j ∨ x i=x j+1 → i=j)
    (out : ∀ i, (x i+1)^d+(x i)^d=b)
    (apart : ∀ i, x i≠z ∧ x i≠z+1) : (z+1)^d+z^d≠b := by
  intro eq
  let u : Unit⊕Bool→GaloisField 2 n:=Sum.elim (fun _=>z) x
  have dis : ∀ i j, u i=u j ∨ u i=u j+1 → i=j := by
    intro i j e
    cases i with
    | inl i =>
      cases j with
      | inl j => exact congrArg Sum.inl (Subsingleton.elim i j)
      | inr j =>
        change z=x j ∨ z=x j+1 at e
        rcases e with e|e
        · exact False.elim ((apart j).1 e.symm)
        · exact False.elim ((apart j).2 (show x j=z+1 by rw [e,CharTwo.add_cancel_right]))
    | inr i =>
      cases j with
      | inl j =>
        change x i=z ∨ x i=z+1 at e
        rcases e with e|e
        · exact False.elim ((apart i).1 e)
        · exact False.elim ((apart i).2 e)
      | inr j => exact congrArg Sum.inr (sep i j e)
  have outs : ∀ i, (u i+1)^d+(u i)^d=b := by
    intro i
    cases i with
    | inl _ => exact eq
    | inr i => exact out i
  have bad:=twice_index_card_le_diffUnif u b dis outs
  have hc : Fintype.card (Unit⊕Bool)=3 := by decide
  rw [hc] at bad
  omega

/-- Fixed labels use single direction pairs with distinct outputs. Matched
labels use all three four-point rows. Under the four-bound, the entire
label set injects into the field, not just the three matched rows. -/
theorem direction_fixed_matching_output_injective {J I : Type*} {n d : ℕ}
    (fixed : J→GaloisField 2 n) (fixedOut : J→GaloisField 2 n)
    (X : (I×Fin 3)×Bool→GaloisField 2 n) (B : I×Fin 3→GaloisField 2 n)
    (fi : Function.Injective fixedOut) (fo : ∀ j, (fixed j+1)^d+(fixed j)^d=fixedOut j)
    (sep : ∀ i j, X i=X j ∨ X i=X j+1 → i=j)
    (out : ∀ j, (X j+1)^d+(X j)^d=B j.1)
    (apart : ∀ j i, X i≠fixed j ∧ X i≠fixed j+1)
    (hδ : OMA.S_oeis_a401119.diffUnif n d≤4) :
    Function.Injective (Sum.elim fixedOut B) := by
  have bi:=direction_two_pair_outputs_injective X B sep out hδ
  have unlike (j : J) (i : I×Fin 3) : fixedOut j≠B i := by
    intro e
    have same (s t : Bool) (he : X (i,s)=X (i,t) ∨ X (i,s)=X (i,t)+1) : s=t :=
      congrArg Prod.snd (sep _ _ he)
    exact direction_full_row_avoids_third (fun t=>X (i,t)) (B i) (fixed j) hδ same
      (fun t=>out (i,t)) (fun t=>apart j (i,t)) ((fo j).trans e)
  intro j i e
  cases j with
  | inl j =>
    cases i with
    | inl i => exact congrArg Sum.inl (fi e)
    | inr i => exact False.elim (unlike j i e)
  | inr j =>
    cases i with
    | inl i => exact False.elim (unlike i j e.symm)
    | inr i => exact congrArg Sum.inr (bi e)

/-- The precise fixed-plus-rectangle capacity, with no involution counting
inside the field lemma. The chosen labels in the codomain are the reciprocal
trace-one output coordinates in the geometric application. -/
theorem direction_fixed_plus_three_capacity {J I C : Type*} [Fintype J] [Fintype I] [Fintype C]
    {n d : ℕ} (fixed : J→GaloisField 2 n) (fixedOut : J→GaloisField 2 n)
    (X : (I×Fin 3)×Bool→GaloisField 2 n) (B : I×Fin 3→GaloisField 2 n)
    (fi : Function.Injective fixedOut) (fo : ∀ j, (fixed j+1)^d+(fixed j)^d=fixedOut j)
    (sep : ∀ i j, X i=X j ∨ X i=X j+1 → i=j)
    (out : ∀ j, (X j+1)^d+(X j)^d=B j.1)
    (apart : ∀ j i, X i≠fixed j ∧ X i≠fixed j+1)
    (hδ : OMA.S_oeis_a401119.diffUnif n d≤4)
    (label : J⊕(I×Fin 3)→C) (decode : C→GaloisField 2 n)
    (hl : ∀ i, decode (label i)=Sum.elim fixedOut B i) :
    Fintype.card J+3*Fintype.card I≤Fintype.card C := by
  have oi:=direction_fixed_matching_output_injective fixed fixedOut X B fi fo sep out apart hδ
  have inj : Function.Injective label := by
    intro i j e
    exact oi ((hl i).symm.trans ((congrArg decode e).trans (hl j)))
  simpa only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Nat.mul_comm] using
    Fintype.card_le_of_injective label inj

theorem direction_fixed_separate_from_rectangle {I : Type*} {K : Type*} [Field K] [CharP K 2]
    {m : ℕ} (V : I×Fin 4→K) (tr : ∀ j, (V j)^(2^m)=V j+1) (u : K)
    (hu : u^(2^m)=u+1) (apart : ∀ i, V i≠u ∧ V i≠u+1) (p : (I×Fin 3)×Bool) :
    directionRectangleInput V p≠u ∧ directionRectangleInput V p≠u+1 := by
  have hu' : (u+1)^(2^m)=u+1+1 := by rw [add_pow_char_pow,one_pow,hu]
  have hn : u≠u+1 := by
    intro e
    exact zero_ne_one (add_left_cancel (show u+0=u+1 by rw [add_zero];exact e))
  have hsum : u+(u+1)=1 := by rw [←add_assoc,CharTwo.add_self_eq_zero u,zero_add]
  have norm : u/(u+(u+1))=u := by rw [hsum,div_one]
  have block (eq : directionRectangleInput V p=u ∨ directionRectangleInput V p=u+1) : False := by
    have e : directionRectangleInput V p=u/(u+(u+1)) ∨
        directionRectangleInput V p=u/(u+(u+1))+1 := by rw [norm];exact eq
    have ends:=direction_unordered_equal (tr (directionLeftID p)) (tr (directionRightID p))
      hu hu' hn e
    rcases ends with x|x
    · exact (apart _).1 x.1
    · exact (apart _).2 x.1
  exact ⟨fun e=>block (Or.inl e),fun e=>block (Or.inr e)⟩

end

section

def directionTraceSet (m : ℕ) : Set (GaloisField 2 (m+m)) :=
  {z | z^(2^m)=z ∧ asTraceSum m z=1}

theorem direction_trace_bit_of_fixed {K : Type*} [Field K] [CharP K 2]
    {m : ℕ} {z : K} (hz : z^(2^m)=z) : asTraceSum m z=0 ∨ asTraceSum m z=1 := by
  let T:=asTraceSum m z
  have he:=asTraceSum_shift m z
  rw [asTraceSum_succ,hz] at he
  have hT : T^2=T := add_right_cancel he
  have h0 : T*(T-1)=0 := calc
    _=T^2-T := by ring
    _=0 := sub_eq_zero.mpr hT
  rcases mul_eq_zero.mp h0 with h|h
  · exact Or.inl h
  · exact Or.inr (sub_eq_zero.mp h)

theorem direction_out_nonzero_of_injective {K : Type*} [Field K] [CharP K 2]
    {d : ℕ} (inj : Function.Injective (fun x : K=>x^d)) (x : K) :
    (x+1)^d+x^d≠0 := by
  intro h
  have e : x+1=x := inj (CharTwo.add_eq_zero.mp h)
  exact one_ne_zero (add_left_cancel (show x+1=x+0 by rw [add_zero];exact e))

/-- Every geometrically full fixed output, consisting of two nonbase pairs,
must have trace-one reciprocal. If the reciprocal trace is zero then the
canonical Artin–Schreier base construction supplies a third disjoint pair. -/
theorem direction_row_eligible {m d : ℕ} (hm : 0< m)
    (invOnBase : ∀ z : GaloisField 2 (m+m), z^(2^m)=z → z^d=z⁻¹)
    (inj : Function.Injective (fun z : GaloisField 2 (m+m)=>z^d))
    (hδ : OMA.S_oeis_a401119.diffUnif (m+m) d≤4)
    (x : Bool→GaloisField 2 (m+m)) (b : GaloisField 2 (m+m))
    (sep : ∀ i j, x i=x j ∨ x i=x j+1 → i=j)
    (out : ∀ i, (x i+1)^d+(x i)^d=b)
    (nf : ∀ i, (x i)^(2^m)≠x i) (bf : b^(2^m)=b) :
    b⁻¹∈directionTraceSet m := by
  have hb : b≠0 := fun e=>direction_out_nonzero_of_injective inj _ ((out false).trans e)
  have invfix : (b⁻¹)^(2^m)=b⁻¹ := by rw [inv_pow,bf]
  refine ⟨invfix,?_⟩
  rcases direction_trace_bit_of_fixed invfix with z|one
  · obtain ⟨v,hv,hv1,_,_,vo,_⟩:=asInverse_fixed_pair_of_trace_zero hm hb bf z
    have der : (v+1)^d+v^d=b := by rw [invOnBase _ hv1,invOnBase _ hv,add_comm,vo]
    exact False.elim (direction_two_pairs_avoid_base x b v hδ sep out nf hv der)
  · exact one

theorem direction_normalized_input_nonfixed {K : Type*} [Field K] [CharP K 2]
    {m : ℕ} {u v : K} (hu : u^(2^m)=u+1) (hv : v^(2^m)=v+1) (hne : u≠v) :
    (u/(u+v))^(2^m)≠u/(u+v) := by
  intro e
  have h:=direction_scaled_trace hu hv
  rw [e,CharTwo.add_self_eq_zero] at h
  have hk : u+v≠0 := fun eq=>hne (CharTwo.add_eq_zero.mp eq)
  exact (inv_ne_zero hk) h.symm

/-- The codomain of the geometric injection is the actual trace-one
coordinate subtype in the canonical quadratic field. No cardinal estimate
or assumed list of eligible labels occurs in this conclusion. -/
theorem direction_fixed_matching_injection {J I : Type*} {m d : ℕ} (hm : 0< m)
    (invOnBase : ∀ z : GaloisField 2 (m+m), z^(2^m)=z → z^d=z⁻¹)
    (inj : Function.Injective (fun z : GaloisField 2 (m+m)=>z^d))
    (hδ : OMA.S_oeis_a401119.diffUnif (m+m) d≤4)
    (fixed : J→GaloisField 2 (m+m)) (fixedOut : J→GaloisField 2 (m+m))
    (X : (I×Fin 3)×Bool→GaloisField 2 (m+m)) (B : I×Fin 3→GaloisField 2 (m+m))
    (fi : Function.Injective fixedOut) (fo : ∀ j, (fixed j+1)^d+(fixed j)^d=fixedOut j)
    (fm : ∀ j, (fixedOut j)⁻¹∈directionTraceSet m)
    (sep : ∀ i j, X i=X j ∨ X i=X j+1 → i=j)
    (out : ∀ j, (X j+1)^d+(X j)^d=B j.1)
    (nf : ∀ j, (X j)^(2^m)≠X j)
    (bf : ∀ i, (B i)^(2^m)=B i)
    (apart : ∀ j i, X i≠fixed j ∧ X i≠fixed j+1) :
    Nonempty ((J ⊕(I×Fin 3)) ↪ ↥(directionTraceSet m)) := by
  let Y:=Sum.elim fixedOut B
  have yi : Function.Injective Y :=
    direction_fixed_matching_output_injective fixed fixedOut X B fi fo sep out apart hδ
  have elig : ∀ i, (Y i)⁻¹∈directionTraceSet m := by
    intro i
    cases i with
    | inl j => exact fm j
    | inr i =>
      have same (s t : Bool) (he : X (i,s)=X (i,t) ∨ X (i,s)=X (i,t)+1) : s=t :=
        congrArg Prod.snd (sep _ _ he)
      exact direction_row_eligible hm invOnBase inj hδ (fun t=>X (i,t)) (B i) same
        (fun t=>out (i,t)) (fun t=>nf (i,t)) (bf i)
  refine ⟨⟨fun i=>⟨(Y i)⁻¹,elig i⟩,?_⟩⟩
  intro i j eq
  exact yi (inv_injective (congrArg Subtype.val eq))

end

section

variable {K : Type*} [Field K]

def directionNorm (u : K) : K := u*(u+1)

def directionSigma (d : ℕ) (u : K) : K := u^d/directionDelta d u

variable [CharP K 2]

theorem direction_norm_fixed {m : ℕ} {u : K} (hu : u^(2^m)=u+1) :
    (directionNorm u)^(2^m)=directionNorm u := by
  unfold directionNorm
  rw [mul_pow,trace_one_conjugate m u hu,hu,mul_comm]

theorem direction_norm_trace {m : ℕ} {u : K} (hu : u^(2^m)=u+1) :
    asTraceSum m (directionNorm u)=1 := by
  have he : directionNorm u=u^2+u := by unfold directionNorm;ring
  rw [he,asTraceSum_artinSchreier,hu,add_right_comm,CharTwo.add_self_eq_zero,zero_add]

theorem direction_norm_nonzero {m : ℕ} {u : K} (hu : u^(2^m)=u+1) : directionNorm u≠0 :=
  mul_ne_zero (trace_one_coordinate_nonzero m u hu).1 (trace_one_coordinate_nonzero m u hu).2

theorem direction_sigma_plus_one {d : ℕ} (u : K) (hn : directionDelta d u≠0) :
    directionSigma d u+1=(u+1)^d/directionDelta d u := by
  unfold directionSigma
  apply (eq_div_iff hn).mpr
  rw [add_mul,div_mul_cancel₀ _ hn,one_mul,directionDelta,←add_assoc,CharTwo.add_self_eq_zero,zero_add]

theorem direction_sigma_translate {d : ℕ} (u : K) (hn : directionDelta d u≠0) :
    directionSigma d (u+1)=directionSigma d u+1 := by
  rw [direction_sigma_plus_one _ hn,directionSigma,direction_delta_translate]

theorem direction_sigma_trace_one {d m : ℕ} {u : K} (hu : u^(2^m)=u+1)
    (hn : directionDelta d u≠0) : (directionSigma d u)^(2^m)=directionSigma d u+1 := by
  have hc : (u^d)^(2^m)=(u^(2^m))^d := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
  rw [direction_sigma_plus_one _ hn,directionSigma,div_pow,hc,hu,direction_delta_fixed hu]

theorem direction_reciprocal_square_norm {d m : ℕ} {u : K} (hu : u^(2^m)=u+1)
    (hn : directionDelta d u≠0) (invOnBase : ∀ z : K, z^(2^m)=z → z^d=z⁻¹) :
    ((directionDelta d u)⁻¹)^2=directionNorm u*directionNorm (directionSigma d u) := by
  let p:=directionDelta d u
  have hb : (directionNorm u)^d=(directionNorm u)⁻¹ := invOnBase _ (direction_norm_fixed hu)
  have hp : u^d*(u+1)^d=(directionNorm u)⁻¹ := by rw [←mul_pow];exact hb
  have hs : directionNorm (directionSigma d u)=(u^d*(u+1)^d)*(p⁻¹)^2 := by
    rw [directionNorm,direction_sigma_plus_one u hn,directionSigma]
    change u^d/p*((u+1)^d/p)=(u^d*(u+1)^d)*(p⁻¹)^2
    rw [div_eq_mul_inv,div_eq_mul_inv]
    ring
  change (p⁻¹)^2=_
  rw [hs,hp,←mul_assoc,mul_inv_cancel₀ (direction_norm_nonzero hu),one_mul]

theorem direction_fixed_output_reciprocal {d m : ℕ} {u : K} (hu : u^(2^m)=u+1)
    (hn : directionDelta d u≠0) (invOnBase : ∀ z : K, z^(2^m)=z → z^d=z⁻¹)
    (hfix : directionNorm (directionSigma d u)=directionNorm u) :
    (directionDelta d u)⁻¹=directionNorm u := by
  have e:=direction_reciprocal_square_norm hu hn invOnBase
  rw [hfix,←pow_two] at e
  have h0 : ((directionDelta d u)⁻¹+directionNorm u)^2=0 := by
    rw [as_square_add,e,CharTwo.add_self_eq_zero]
  exact CharTwo.add_eq_zero.mp (eq_zero_of_pow_eq_zero h0)

theorem direction_norm_pair_iff {u v : K} :
    directionNorm u=directionNorm v ↔ u=v ∨ u=v+1 := by
  constructor
  · intro h
    apply as_quadratic_same_pair
    have eq (z : K) : z^2+z=directionNorm z := by unfold directionNorm;ring
    rw [eq,eq,h]
  · rintro (rfl|rfl)
    · rfl
    · unfold directionNorm
      rw [CharTwo.add_cancel_right,mul_comm]

/-- The trace-one coordinates are realized in the actual canonical quadratic
field. No choice of a primitive polynomial or auxiliary field model is made. -/
theorem exists_direction_of_trace_coordinate {m : ℕ} (hm : 0< m)
    (z : ↥(directionTraceSet m)) :
    ∃ u : GaloisField 2 (m+m), u^(2^m)=u+1 ∧ directionNorm u=z.val := by
  obtain ⟨fixed,trace⟩:=z.property
  have h0:=asTraceSum_double_of_fixed fixed
  obtain ⟨u,hu⟩:=(galoisField_artinSchreier_iff (n:=m+m) (by omega) z.val).mpr h0
  have he : u^(2^m)+u=1 := by rw [←asTraceSum_artinSchreier,hu,trace]
  have hq : u^(2^m)=u+1 := calc
    _=(u^(2^m)+u)+u := by rw [add_assoc,CharTwo.add_self_eq_zero u,add_zero]
    _=u+1 := by rw [he,add_comm]
  exact ⟨u,hq,(show directionNorm u=u^2+u by unfold directionNorm;ring).trans hu⟩

/-- Under the full square normal form, the normalized conjugate directions
keep exactly the same derivative p. Consequently their quotient action is
involutive, with no intermediate cyclic-group cardinal bound. -/
theorem direction_sigma_delta_of_double {d m : ℕ} {u : K} (hu : u^(2^m)=u+1)
    (hn : directionDelta d u≠0) (invOnBase : ∀ z : K, z^(2^m)=z → z^d=z⁻¹)
    (double : (u^d)^d+((u+1)^d)^d=1) :
    directionDelta d (directionSigma d u)=directionDelta d u := by
  let p:=directionDelta d u
  have pf : p^(2^m)=p := direction_delta_fixed hu
  have rest : p^d=p⁻¹ := invOnBase p pf
  rw [directionDelta,direction_sigma_plus_one _ hn]
  change (u^d/p)^d+((u+1)^d/p)^d=p
  rw [div_pow,div_pow,rest,←add_div,double,one_div,inv_inv]

theorem direction_sigma_square_of_double {d m : ℕ} {u : K} (hu : u^(2^m)=u+1)
    (hn : directionDelta d u≠0) (invOnBase : ∀ z : K, z^(2^m)=z → z^d=z⁻¹)
    (double : (u^d)^d+((u+1)^d)^d=1) :
    directionSigma d (directionSigma d u)=(u^d)^d := by
  let p:=directionDelta d u
  have pd : p^d=p⁻¹ := invOnBase _ (direction_delta_fixed hu)
  have parent:=direction_sigma_delta_of_double hu hn invOnBase double
  change (u^d/p)^d/directionDelta d (directionSigma d u)=(u^d)^d
  rw [parent,div_pow,pd]
  change ((u^d)^d/p⁻¹)/p=(u^d)^d
  rw [div_eq_mul_inv,div_eq_mul_inv,inv_inv,mul_assoc,mul_inv_cancel₀ hn,mul_one]

end

end MathFleet.W23.A401119
