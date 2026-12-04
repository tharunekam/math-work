import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.DyadicFieldArithmetic
import FleetResearch.W23.A401119.DyadicNormalizedPairs
import FleetResearch.W23.A401119.DyadicMatching
import Mathlib

namespace MathFleet.W23.A401119

section



theorem direction_edge_code_distinct : ∀ (r : Fin 3) (b : Bool),
    (directionEdgeCode r b).1≠(directionEdgeCode r b).2 := by decide +kernel

theorem twice_index_card_le_diffUnif {ι : Type*} [Fintype ι] {n d : ℕ}
    (x : ι → GaloisField 2 n) (b : GaloisField 2 n)
    (hsep : ∀ i j, x i=x j ∨ x i=x j+1 → i=j)
    (hout : ∀ i, (x i+1)^d+(x i)^d=b) :
    2*Fintype.card ι ≤ OMA.S_oeis_a401119.diffUnif n d := by
  classical
  let f : ι × Bool → GaloisField 2 n := fun p => if p.2 then x p.1+1 else x p.1
  have hn (y : GaloisField 2 n) : y≠y+1 := by
    intro e
    exact zero_ne_one (add_left_cancel (show y+0=y+1 by rw [add_zero];exact e))
  have hinj : Function.Injective f := by
    rintro ⟨i,u⟩ ⟨j,v⟩ e
    cases u <;> cases v
    · exact Prod.ext (hsep i j (Or.inl e)) rfl
    · have he : x i=x j+1 := e
      have hij := hsep i j (Or.inr he)
      subst j
      exact False.elim (hn (x i) he)
    · have he : x i+1=x j := e
      have hji := hsep j i (Or.inr he.symm)
      subst j
      exact False.elim (hn (x i) he.symm)
    · have he : x i+1=x j+1 := e
      exact Prod.ext (hsep i j (Or.inl (add_right_cancel he))) rfl
  have hmem : ∀ p ∈ (Set.univ:Set (ι × Bool)), f p ∈ differenceFiber d (1:GaloisField 2 n) b := by
    rintro ⟨i,v⟩ _
    cases v
    · exact hout i
    · change (x i+1+1)^d+(x i+1)^d=b
      rw [CharTwo.add_cancel_right,add_comm,hout]
  have hc := Set.ncard_le_ncard_of_injOn f hmem hinj.injOn
  have hi : 2*Fintype.card ι ≤ (differenceFiber d (1:GaloisField 2 n) b).ncard := by
    simpa [Nat.card_eq_fintype_card,Nat.mul_comm] using hc
  exact hi.trans (ncard_differenceFiber_le_diffUnif n d 1 b one_ne_zero)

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

theorem direction_three_codes_injective {I : Type*} {i j : I} (hne : i≠j) :
    Function.Injective (![(i,false),(i,true),(j,false)] : Fin 3 → I×Bool) := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all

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

end

section

variable {K : Type*} [Field K] [CharP K 2]

theorem asInverse_interior_derivative {x : K} (hx : x≠0) (hy : x+1≠0) :
    x⁻¹+(x+1)⁻¹=(x^2+x)⁻¹ := by
  have hp : x^2+x=x*(x+1) := by ring
  rw [hp]
  apply mul_right_cancel₀ (mul_ne_zero hx hy)
  calc
    (x⁻¹+(x+1)⁻¹)*(x*(x+1))=x⁻¹*x*(x+1)+(x+1)⁻¹*(x+1)*x := by ring
    _ = 1 := by rw [inv_mul_cancel₀ hx,inv_mul_cancel₀ hy,one_mul,one_mul,add_right_comm,
      CharTwo.add_self_eq_zero,zero_add]
    _ = _ := (inv_mul_cancel₀ (mul_ne_zero hx hy)).symm

theorem asInverse_interior_iff {x b : K} (hx : x≠0) (hy : x+1≠0) :
    x⁻¹+(x+1)⁻¹=b ↔ x^2+x=b⁻¹ := by
  rw [asInverse_interior_derivative hx hy]
  constructor
  · intro h
    simpa only [inv_inv] using congrArg (fun z:K=>z⁻¹) h
  · intro h
    rw [h,inv_inv]

theorem as_exists_fixed_root_iff {m : ℕ} (hm : 0 < m) {c : GaloisField 2 (m+m)}
    (hc : c^(2^m)=c) :
    (∃ y : GaloisField 2 (m+m), y^(2^m)=y ∧ y^2+y=c) ↔ asTraceSum m c=0 := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    rw [asTraceSum_artinSchreier,hy]
    exact CharTwo.add_self_eq_zero y
  · intro htr
    obtain ⟨y,hy⟩ := (galoisField_artinSchreier_iff (n:=m+m) (by omega) c).mpr
      (asTraceSum_double_of_fixed hc)
    have hyadd : y^(2^m)+y=0 := by rw [←asTraceSum_artinSchreier,hy,htr]
    exact ⟨y,CharTwo.add_eq_zero.mp hyadd,hy⟩

theorem as_nonzero_root_interior {x c : K} (hc : c≠0) (hx : x^2+x=c) :
    x≠0 ∧ x+1≠0 := by
  constructor
  · intro h
    apply hc
    simpa [h] using hx.symm
  · intro h
    have h1 : x=1 := CharTwo.add_eq_zero.mp h
    apply hc
    simpa [h1,CharTwo.add_self_eq_zero] using hx.symm

theorem asInverse_fixed_pair_of_trace_zero {m : ℕ} (hm : 0 < m) {b : GaloisField 2 (m+m)}
    (hb : b≠0) (hfix : b^(2^m)=b) (htr : asTraceSum m b⁻¹=0) :
    ∃ t : GaloisField 2 (m+m), t^(2^m)=t ∧ (t+1)^(2^m)=t+1 ∧ t≠0 ∧ t+1≠0 ∧
      t⁻¹+(t+1)⁻¹=b ∧ ∀ x : GaloisField 2 (m+m),
        x≠0 → x+1≠0 → x⁻¹+(x+1)⁻¹=b → x=t ∨ x=t+1 := by
  have hc : (b⁻¹)^(2^m)=b⁻¹ := by rw [inv_pow,hfix]
  obtain ⟨t,ht,he⟩ := (as_exists_fixed_root_iff hm hc).mpr htr
  obtain ⟨ht0,ht1⟩ := as_nonzero_root_interior (inv_ne_zero hb) he
  refine ⟨t,ht,?_,ht0,ht1,(asInverse_interior_iff ht0 ht1).mpr he,?_⟩
  · rw [add_pow_char_pow,one_pow,ht]
  · intro x hx hy e
    exact as_quadratic_same_pair (((asInverse_interior_iff hx hy).mp e).trans he.symm)

end

section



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
    have der : (v+1)^d+v^d=b := by
      rw [invOnBase _ hv1,invOnBase _ hv]
      exact (add_comm ((v+1)⁻¹) (v⁻¹)).trans vo
    exact False.elim (direction_two_pairs_avoid_base x b v hδ sep out nf hv der)
  · exact one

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
variable [CharP K 2]

theorem trace_one_coordinate_nonzero (m : ℕ) (x : K) (htr : x^(2^m)=x+1) :
    x≠0 ∧ x+1≠0 := by
  constructor
  · intro h
    subst x
    rw [zero_pow (pow_ne_zero m (by decide : (2:ℕ)≠0)),zero_add] at htr
    exact zero_ne_one htr
  · intro h
    have hx : x = 1 := CharTwo.add_eq_zero.mp h
    rw [h, hx, one_pow] at htr
    exact one_ne_zero htr

theorem direction_norm_nonzero {m : ℕ} {u : K} (hu : u^(2^m)=u+1) : directionNorm u≠0 :=
  mul_ne_zero (trace_one_coordinate_nonzero m u hu).1 (trace_one_coordinate_nonzero m u hu).2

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

theorem direction_scaled_trace {m : ℕ} {u v : K}
    (hu : u^(2^m)=u+1) (hv : v^(2^m)=v+1) :
    (u/(u+v))^(2^m)+u/(u+v)=(u+v)⁻¹ := by
  rw [div_pow,hu,direction_sum_fixed hu hv,←add_div]
  have h : u+1+u=1 := by rw [add_right_comm,CharTwo.add_self_eq_zero,zero_add]
  rw [h,one_div]

end

section

variable {K : Type*} [Field K] [CharP K 2]

theorem direction_ordered_equal {m : ℕ} {u v a b : K}
    (hu : u^(2^m)=u+1) (hv : v^(2^m)=v+1)
    (ha : a^(2^m)=a+1) (hb : b^(2^m)=b+1) (hne : a≠b)
    (h : u/(u+v)=a/(a+b)) : u=a ∧ v=b := by
  have tr:=direction_scaled_trace hu hv
  rw [h,direction_scaled_trace ha hb] at tr
  have hs : u+v=a+b := inv_injective tr.symm
  have hab : a+b≠0 := fun e=>hne (CharTwo.add_eq_zero.mp e)
  rw [hs] at h
  have h0 : u=a := by
    have he:=congrArg (fun z : K=>z*(a+b)) h
    simpa only [div_mul_cancel₀ _ hab] using he
  exact ⟨h0,add_left_cancel ((congrArg (fun z : K=>z+v) h0).symm.trans hs)⟩

theorem direction_unordered_equal {m : ℕ} {u v a b : K}
    (hu : u^(2^m)=u+1) (hv : v^(2^m)=v+1)
    (ha : a^(2^m)=a+1) (hb : b^(2^m)=b+1) (hne : a≠b)
    (h : u/(u+v)=a/(a+b) ∨ u/(u+v)=a/(a+b)+1) :
    (u=a ∧ v=b) ∨ (u=b ∧ v=a) := by
  rcases h with e|e
  · exact Or.inl (direction_ordered_equal hu hv ha hb hne e)
  · apply Or.inr
    rw [direction_scaled_partner hne,add_comm a b] at e
    exact direction_ordered_equal hu hv hb ha hne.symm e

end

section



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

theorem direction_normalized_input_nonfixed {K : Type*} [Field K] [CharP K 2]
    {m : ℕ} {u v : K} (hu : u^(2^m)=u+1) (hv : v^(2^m)=v+1) (hne : u≠v) :
    (u/(u+v))^(2^m)≠u/(u+v) := by
  intro e
  have h:=direction_scaled_trace hu hv
  rw [e,CharTwo.add_self_eq_zero] at h
  have hk : u+v≠0 := fun eq=>hne (CharTwo.add_eq_zero.mp eq)
  exact (inv_ne_zero hk) h.symm

end

section

variable {K : Type*} [Field K]
variable [CharP K 2]

theorem direction_add_exchange (a b c e : K) :
    a+b=c+e ↔ c+a=e+b := by
  have swap (t z x y : K) (w : t+z=x+y) : x+t=y+z := by
    calc
      x+t = (x+t)+(z+z) := by rw [CharTwo.add_self_eq_zero,add_zero]
      _ = (x+(t+z))+z := by ring
      _ = (x+(x+y))+z := by rw [w]
      _ = (x+x)+(y+z) := by ring
      _ = y+z := by rw [CharTwo.add_self_eq_zero,zero_add]
  constructor
  · exact swap a b c e
  · intro h
    have v:=swap c a e b h
    simpa only [add_comm b a,add_comm e c] using v.symm

end

section

variable {K : Type*} [Field K] [CharP K 2]

theorem direction_secant_translate {d : ℕ} {u v : K}
    (h : directionDelta d u=directionDelta d v) :
    directionSecant d (u+1) (v+1)=directionSecant d u v := by
  have hv : (u+1)^d+(v+1)^d=u^d+v^d := (direction_add_exchange _ _ _ _).mpr h
  have same : u+1+(v+1)=u+v := calc
    _=u+v+(1+1) := by ring
    _=u+v := by rw [CharTwo.add_self_eq_zero (1:K),add_zero]
  unfold directionSecant
  rw [same,hv]

theorem direction_secant_cross {d : ℕ} {u v : K}
    (h : directionDelta d u=directionDelta d v) :
    directionSecant d (u+1) v=directionSecant d u (v+1) := by
  have h' : directionDelta d u=directionDelta d (v+1) :=
    h.trans (direction_delta_translate d v).symm
  simpa only [CharTwo.add_cancel_right] using direction_secant_translate h'

theorem direction_secant_partner (d : ℕ) (u : K) :
    directionSecant d u (u+1)=directionDelta d u := by
  unfold directionDelta directionSecant
  rw [←add_assoc,CharTwo.add_self_eq_zero u,zero_add,one_mul]

theorem direction_rectangle_outputs {d : ℕ} {u v : K} (hp : directionDelta d u=directionDelta d v)
    (r : Fin 3) (b : Bool) :
    directionSecant d (directionVertices u v (directionEdgeCode r b).1)
      (directionVertices u v (directionEdgeCode r b).2)=directionRow d u v r := by
  fin_cases r <;> cases b
  · exact direction_secant_partner d u
  · exact (direction_secant_partner d v).trans hp.symm
  · rfl
  · exact direction_secant_translate hp
  · rfl
  · exact direction_secant_cross hp

end

section



theorem direction_edge_code_separated : ∀ (r s : Fin 3) (b c : Bool),
    (((directionEdgeCode r b).1=(directionEdgeCode s c).1 ∧
       (directionEdgeCode r b).2=(directionEdgeCode s c).2) ∨
     ((directionEdgeCode r b).1=(directionEdgeCode s c).2 ∧
       (directionEdgeCode r b).2=(directionEdgeCode s c).1)) → r=s ∧ b=c := by decide +kernel

theorem direction_edge_id_separated {I : Type*} {p t : (I×Fin 3)×Bool}
    (e : (directionLeftID p=directionLeftID t ∧ directionRightID p=directionRightID t) ∨
      (directionLeftID p=directionRightID t ∧ directionRightID p=directionLeftID t)) : p=t := by
  rcases p with ⟨⟨i,r⟩,b⟩
  rcases t with ⟨⟨j,s⟩,c⟩
  have ij : i=j := by
    rcases e with h|h
    · exact congrArg Prod.fst h.1
    · exact congrArg Prod.fst h.1
  have codes : r=s ∧ b=c := by
    apply direction_edge_code_separated
    rcases e with h|h
    · exact Or.inl ⟨congrArg (fun z : I × Fin 4 => z.2) h.1,congrArg (fun z : I × Fin 4 => z.2) h.2⟩
    · exact Or.inr ⟨congrArg (fun z : I × Fin 4 => z.2) h.1,congrArg (fun z : I × Fin 4 => z.2) h.2⟩
  exact Prod.ext (Prod.ext ij codes.1) codes.2

end

section

variable {K : Type*} [Field K] [CharP K 2]

theorem direction_rectangle_pair_separated {I : Type*} {m : ℕ} (V : I×Fin 4→K)
    (vi : Function.Injective V) (tr : ∀ j, (V j)^(2^m)=V j+1) :
    ∀ p t, directionRectangleInput V p=directionRectangleInput V t ∨
      directionRectangleInput V p=directionRectangleInput V t+1 → p=t := by
  intro p t e
  have ne : V (directionLeftID t)≠V (directionRightID t) := by
    intro eq
    exact direction_edge_code_distinct _ _ (congrArg Prod.snd (vi eq))
  have ends:=direction_unordered_equal (tr (directionLeftID p)) (tr (directionRightID p))
    (tr (directionLeftID t)) (tr (directionRightID t)) ne e
  apply direction_edge_id_separated
  rcases ends with h|h
  · exact Or.inl ⟨vi h.1,vi h.2⟩
  · exact Or.inr ⟨vi h.1,vi h.2⟩

end

section

variable {K : Type*} [Field K]
variable [CharP K 2]

theorem direction_secant_fixed_iff {m d : ℕ} {u v : K}
    (hu : u^(2^m)=u+1) (hv : v^(2^m)=v+1) (hne : u≠v) :
    (directionSecant d u v)^(2^m)=directionSecant d u v ↔
      directionDelta d u=directionDelta d v := by
  have hk : u+v≠0 := fun e=>hne (CharTwo.add_eq_zero.mp e)
  have comm (x : K) : (x^d)^(2^m)=(x^(2^m))^d := by
    rw [←pow_mul,←pow_mul,Nat.mul_comm]
  unfold directionSecant directionDelta
  rw [mul_pow,direction_sum_fixed hu hv,add_pow_char_pow,comm u,comm v,hu,hv]
  constructor
  · intro e
    exact (direction_add_exchange _ _ _ _).mp (mul_left_cancel₀ hk e)
  · intro e
    exact congrArg (fun z=>(u+v)*z) ((direction_add_exchange _ _ _ _).mpr e)

end

section



theorem direction_vertices_common_delta {K : Type*} [Field K] [CharP K 2] {d : ℕ} {u v : K}
    (h : directionDelta d u=directionDelta d v) (k : Fin 4) :
    directionDelta d (directionVertices u v k)=directionDelta d u := by
  fin_cases k
  · rfl
  · exact direction_delta_translate _ _
  · exact h.symm
  · exact (direction_delta_translate _ _).trans h.symm

theorem direction_vertices_norm {K : Type*} [Field K] [CharP K 2] (u v : K) (k : Fin 4) :
    directionNorm (directionVertices u v k)=
      (if directionSideIndex k then directionNorm v else directionNorm u) := by
  fin_cases k <;> first | rfl | exact direction_norm_translate _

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
  apply congrArg (fun z : Fin 4 => (i,z))
  fin_cases k <;> fin_cases l <;>
    first
    | rfl
    | exact False.elim ((by decide : false ≠ true) side)
    | exact False.elim ((by decide : true ≠ false) side)
    | exact False.elim (neq (u i) e)
    | exact False.elim (neq (u i) e.symm)
    | exact False.elim (neq (v i) e)
    | exact False.elim (neq (v i) e.symm)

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

open OMA.S_oeis_a401119

theorem dyadic_only_inverse_and_odd (k : ℕ) :
    onlyOrdinaryReciprocalFixed (2^(k+1)) ∧ Odd (a (2^(k+1))) := by
  apply all_dyadic_odd_of_fixed_direction_sieve _ k
  intro m hm _ e _ _ hn hs hδ
  exact direction_normalized_modular_sign hm hn hs hδ

theorem odd_a_of_positive_dyadic_degree {k : ℕ} (hk : 0 < k) : Odd (a (2^k)) := by
  cases k with
  | zero => omega
  | succ k => exact (dyadic_only_inverse_and_odd k).2

end

end MathFleet.W23.A401119
