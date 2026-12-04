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

section

def directionSideIndex : Fin 4→Bool := ![false,false,true,true]

theorem direction_norm_translate {K : Type*} [Field K] [CharP K 2] (u : K) :
    directionNorm (u+1)=directionNorm u := by
  unfold directionNorm
  rw [CharTwo.add_cancel_right,mul_comm]

theorem direction_vertices_norm {K : Type*} [Field K] [CharP K 2] (u v : K) (k : Fin 4) :
    directionNorm (directionVertices u v k)=
      (if directionSideIndex k then directionNorm v else directionNorm u) := by
  fin_cases k <;> first | rfl | exact direction_norm_translate _

theorem direction_vertices_trace {K : Type*} [Field K] [CharP K 2] {m : ℕ} {u v : K}
    (hu : u^(2^m)=u+1) (hv : v^(2^m)=v+1) (k : Fin 4) :
    (directionVertices u v k)^(2^m)=directionVertices u v k+1 := by
  have rise (x : K) (e : x^(2^m)=x+1) : (x+1)^(2^m)=x+1+1 := by rw [add_pow_char_pow,one_pow,e]
  fin_cases k <;> first | exact hu | exact rise u hu | exact hv | exact rise v hv

theorem direction_vertices_common_delta {K : Type*} [Field K] [CharP K 2] {d : ℕ} {u v : K}
    (h : directionDelta d u=directionDelta d v) (k : Fin 4) :
    directionDelta d (directionVertices u v k)=directionDelta d u := by
  fin_cases k
  · rfl
  · exact direction_delta_translate _ _
  · exact h.symm
  · exact (direction_delta_translate _ _).trans h.symm

theorem direction_vertices_injective {I K : Type*} [Field K] [CharP K 2] (u v : I→K)
    (hi : Function.Injective (fun a : I×Bool=>if a.2 then directionNorm (v a.1) else directionNorm (u a.1))) :
    Function.Injective (fun p : I×Fin 4=>directionVertices (u p.1) (v p.1) p.2) := by
  rintro ⟨i,k⟩ ⟨j,l⟩ e
  have he : (i,directionSideIndex k)=(j,directionSideIndex l) := by
    apply hi
    exact (direction_vertices_norm (u i) (v i) k).symm.trans
      ((congrArg directionNorm e).trans (direction_vertices_norm (u j) (v j) l))
  have ij : i=j := congrArg Prod.fst he
  subst j
  have side : directionSideIndex k=directionSideIndex l := congrArg Prod.snd he
  have neq (a : K) : a≠a+1 := by
    intro h
    exact zero_ne_one (add_left_cancel (show a+0=a+1 by rw [add_zero];exact h))
  apply Prod.ext rfl
  fin_cases k <;> fin_cases l <;> first | rfl | exact False.elim (Bool.noConfusion side) |
    exact False.elim (neq _ e) | exact False.elim (neq _ e.symm)

theorem direction_derivative_of_restriction {K : Type*} [Field K] [CharP K 2] {m d : ℕ}
    (rest : ∀ a : K, a^(2^m)=a → a^d=a⁻¹) {u v : K}
    (hu : u^(2^m)=u+1) (hv : v^(2^m)=v+1) (hne : u≠v) :
    (u/(u+v)+1)^d+(u/(u+v))^d=directionSecant d u v := by
  rw [direction_scaled_partner hne,div_pow,div_pow,rest _ (direction_sum_fixed hu hv)]
  unfold directionSecant
  simp only [div_eq_mul_inv,inv_inv]
  ring

/-- Geometric fixed-plus-three injection without any hypothesized derivative
rows, output distinctness or trace eligibility. Inputs are disjoint direction
coordinates, partitioned into fixed labels and equal-derivative matching pairs. -/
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
      exact Sum.noConfusion he
    refine ⟨fun eq=>sep (congrArg directionNorm eq),?_⟩
    intro eq
    exact sep ((congrArg directionNorm eq).trans (direction_norm_translate _))
  have frm (j : J) : (H j)⁻¹∈directionTraceSet m := by
    rw [reci]
    exact ⟨direction_norm_fixed (ft j),direction_norm_trace (ft j)⟩
  exact direction_fixed_matching_injection hm rest inj hδ f H X E hi
    (fun j=>add_comm _ _) frm (direction_rectangle_pair_separated V vi tr) out nf ef apart

end

section

def directionPoint {m : ℕ} (u : GaloisField 2 (m+m)) (hu : u^(2^m)=u+1) :
    ↥(directionTraceSet m) := ⟨directionNorm u,direction_norm_fixed hu,direction_norm_trace hu⟩

noncomputable def directionChoice {m : ℕ} (hm : 0< m) (z : ↥(directionTraceSet m)) :
    GaloisField 2 (m+m) := Classical.choose (exists_direction_of_trace_coordinate hm z)

theorem directionChoice_spec {m : ℕ} (hm : 0< m) (z : ↥(directionTraceSet m)) :
    (directionChoice hm z)^(2^m)=directionChoice hm z+1 ∧ directionNorm (directionChoice hm z)=z.val :=
  Classical.choose_spec (exists_direction_of_trace_coordinate hm z)

theorem direction_delta_ne_zero {K : Type*} [Field K] [CharP K 2] {d : ℕ}
    (inj : Function.Injective (fun a : K=>a^d)) (u : K) : directionDelta d u≠0 := by
  intro h
  exact direction_out_nonzero_of_injective inj u ((add_comm _ _).trans h)

noncomputable def directionAction {m d : ℕ} (hm : 0< m)
    (inj : Function.Injective (fun a : GaloisField 2 (m+m)=>a^d)) (z : ↥(directionTraceSet m)) :
    ↥(directionTraceSet m) :=
  directionPoint (directionSigma d (directionChoice hm z))
    (direction_sigma_trace_one (directionChoice_spec hm z).1 (direction_delta_ne_zero inj _))

theorem direction_norm_sigma_respects_pair {K : Type*} [Field K] [CharP K 2] {d : ℕ}
    (inj : Function.Injective (fun a : K=>a^d)) {u v : K} (h : directionNorm u=directionNorm v) :
    directionNorm (directionSigma d u)=directionNorm (directionSigma d v) := by
  rcases direction_norm_pair_iff.mp h with e|e
  · rw [e]
  · rw [e,direction_sigma_translate _ (direction_delta_ne_zero inj _),direction_norm_translate]

theorem direction_delta_respects_pair {K : Type*} [Field K] [CharP K 2] {d : ℕ}
    {u v : K} (h : directionNorm u=directionNorm v) : directionDelta d u=directionDelta d v := by
  rcases direction_norm_pair_iff.mp h with e|e
  · rw [e]
  · rw [e,direction_delta_translate]

theorem directionAction_at {m d : ℕ} (hm : 0< m)
    (inj : Function.Injective (fun a : GaloisField 2 (m+m)=>a^d))
    (u : GaloisField 2 (m+m)) (hu : u^(2^m)=u+1) :
    directionAction hm inj (directionPoint u hu)=directionPoint (directionSigma d u)
      (direction_sigma_trace_one hu (direction_delta_ne_zero inj _)) := by
  apply Subtype.ext
  exact direction_norm_sigma_respects_pair inj (directionChoice_spec hm (directionPoint u hu)).2

theorem direction_double_sum {K : Type*} [Field K] [CharP K 2] {m d : ℕ}
    (square : (∀ x : K, (x^d)^d=x) ∨ (∀ x : K, (x^d)^d=x^(2^m)))
    {u : K} (hu : u^(2^m)=u+1) : (u^d)^d+((u+1)^d)^d=1 := by
  rcases square with hid|hfrob
  · rw [hid,hid,←add_assoc,CharTwo.add_self_eq_zero u,zero_add]
  · rw [hfrob,hfrob,trace_one_conjugate m u hu,hu,add_right_comm,CharTwo.add_self_eq_zero u,zero_add]

theorem directionAction_involutive {m d : ℕ} (hm : 0< m)
    (rest : ∀ a : GaloisField 2 (m+m), a^(2^m)=a → a^d=a⁻¹)
    (inj : Function.Injective (fun a : GaloisField 2 (m+m)=>a^d))
    (square : (∀ a : GaloisField 2 (m+m), (a^d)^d=a) ∨ (∀ a : GaloisField 2 (m+m), (a^d)^d=a^(2^m))) :
    Function.Involutive (directionAction hm inj) := by
  intro z
  let u:=directionChoice hm z
  have hu : u^(2^m)=u+1 := (directionChoice_spec hm z).1
  have hz : directionPoint u hu=z := Subtype.ext (directionChoice_spec hm z).2
  have hσ:=direction_sigma_trace_one hu (direction_delta_ne_zero inj u)
  have hdouble:=direction_sigma_square_of_double hu (direction_delta_ne_zero inj u) rest
    (direction_double_sum square hu)
  calc
    directionAction hm inj (directionAction hm inj z) =
      directionAction hm inj (directionPoint (directionSigma d u) hσ) := rfl
    _=directionPoint (directionSigma d (directionSigma d u))
        (direction_sigma_trace_one hσ (direction_delta_ne_zero inj _)) :=
      directionAction_at hm inj _ hσ
    _=directionPoint u hu := by
      apply Subtype.ext
      change directionNorm (directionSigma d (directionSigma d u))=directionNorm u
      rw [hdouble]
      rcases square with a|b
      · rw [a]
      · rw [b,hu,direction_norm_translate]
    _=z := hz

/-- The genuine field-dependent bottleneck: given fixed-coordinate labels
and pairs z,Φ(z) with no repeated labels, build the field injection directly.
The index types are free for the independent finite involution partition. -/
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

end

section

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

end

section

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

theorem direction_ratio_sigma {K : Type*} [Field K] [CharP K 2] {d m : ℕ}
    {u : K} (hu : u^(2^m)=u+1) (hn : directionDelta d u≠0) :
    (directionSigma d u+1)/directionSigma d u=((u+1)/u)^d := by
  have h0 : u^d≠0 := pow_ne_zero _ (trace_one_coordinate_nonzero m u hu).1
  rw [direction_sigma_plus_one _ hn,directionSigma,div_pow]
  field_simp [hn,h0]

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

theorem direction_circle_unit_generator {m : ℕ} (hm : 0 < m) :
    ∃ a : (GaloisField 2 (m+m))ˣ, orderOf a=2^m+1 := by
  let K:=GaloisField 2 (m+m)
  let q:=2^m
  have qp : 0 < q := Nat.pow_pos (by decide) _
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

/-- End of the direction geometry: triviality of the action implies
the exponent is one of the two signs on the complete norm-one circle. -/
theorem direction_exponent_sign_of_square {m d : ℕ} (hm : 0 < m)
    (rest : ∀ a : GaloisField 2 (m+m), a^(2^m)=a → a^d=a⁻¹)
    (inj : Function.Injective (fun a : GaloisField 2 (m+m)=>a^d))
    (square : (∀ a : GaloisField 2 (m+m), (a^d)^d=a) ∨ (∀ a : GaloisField 2 (m+m), (a^d)^d=a^(2^m)))
    (hδ : OMA.S_oeis_a401119.diffUnif (m+m) d≤4) :
    d%(2^m+1)=1 ∨ d%(2^m+1)=2^m := by
  let K:=GaloisField 2 (m+m)
  let q:=2^m
  have qp : 0 < q := Nat.pow_pos (by decide) _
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

end

section

theorem direction_pow_period_reduce {K : Type*} [Field K] {x : K} {N : ℕ} (hp : x^N=1) (a : ℕ) :
    x^a=x^(a%N) := calc
  _ = x^(a%N+N*(a/N)) := congrArg (fun i : ℕ=>x^i) (Nat.mod_add_div a N).symm
  _ = _ := by rw [pow_add,pow_mul,hp,one_pow,mul_one]

theorem direction_subfield_inverse_of_residue {K : Type*} [Field K] {m d : ℕ} (hm : 2≤ m)
    (hn : d%(2^m-1)=2^m-2) (x : K) (hx : x^(2^m)=x) : x^d=x⁻¹ := by
  let q:=2^m
  have hq : 4≤q := Nat.pow_le_pow_right (by decide : 0 < 2) hm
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

/-- Statement ready for the orbit-normalization theorem: all hypotheses are
residues, the characteristic-two dimension, and the exact differential bound. -/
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

end MathFleet.W23.A401119
