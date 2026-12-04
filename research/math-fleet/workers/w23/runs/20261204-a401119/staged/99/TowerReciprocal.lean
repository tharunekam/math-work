import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.TowerField
import Mathlib

namespace MathFleet.W23.A401119

section



theorem direction_double_sum {K : Type*} [Field K] [CharP K 2] {m d : ℕ}
    (square : (∀ x : K, (x^d)^d=x) ∨ (∀ x : K, (x^d)^d=x^(2^m)))
    {u : K} (hu : u^(2^m)=u+1) : (u^d)^d+((u+1)^d)^d=1 := by
  rcases square with hid|hfrob
  · rw [hid,hid,←add_assoc,CharTwo.add_self_eq_zero u,zero_add]
  · rw [hfrob,hfrob,trace_one_conjugate m u hu,hu,add_right_comm,CharTwo.add_self_eq_zero u,zero_add]

end

section

variable {K : Type*} [Field K]
variable [CharP K 2]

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

theorem direction_delta_respects_pair {K : Type*} [Field K] [CharP K 2] {d : ℕ}
    {u v : K} (h : directionNorm u=directionNorm v) : directionDelta d u=directionDelta d v := by
  rcases direction_norm_pair_iff.mp h with e|e
  · rw [e]
  · rw [e,direction_delta_translate]

def directionEdgeCode (r : Fin 3) (b : Bool) : Fin 4×Fin 4 :=
  if b then (![(2,3),(1,3),(1,2)] : Fin 3→Fin 4×Fin 4) r
  else (![(0,1),(0,2),(0,3)] : Fin 3→Fin 4×Fin 4) r

def directionLeftID {I : Type*} (p : (I×Fin 3)×Bool) : I×Fin 4 :=
  (p.1.1,(directionEdgeCode p.1.2 p.2).1)

def directionRightID {I : Type*} (p : (I×Fin 3)×Bool) : I×Fin 4 :=
  (p.1.1,(directionEdgeCode p.1.2 p.2).2)

end

section

variable {K : Type*} [Field K] [CharP K 2]

def directionRectangleInput {I : Type*} (V : I×Fin 4→K) (p : (I×Fin 3)×Bool) : K :=
  V (directionLeftID p)/(V (directionLeftID p)+V (directionRightID p))

end

section

variable {K : Type*} [Field K]

def directionSecant (d : ℕ) (u v : K) : K := (u+v)*(u^d+v^d)

end

section

variable {K : Type*} [Field K] [CharP K 2]

def directionRow (d : ℕ) (u v : K) : Fin 3→K :=
  ![directionDelta d u,directionSecant d u v,directionSecant d u (v+1)]

end

section



def directionSideIndex : Fin 4→Bool := ![false,false,true,true]

end

section

variable {K : Type*} [Field K] [CharP K 2]

def directionVertices (u v : K) : Fin 4→K := ![u,u+1,v,v+1]

end

section

variable {K : Type*} [Field K]
variable [CharP K 2]

theorem direction_scaled_partner {u v : K} (hne : u≠v) :
    u/(u+v)+1=v/(u+v) := by
  have hk : u+v≠0 := fun e=>hne (CharTwo.add_eq_zero.mp e)
  apply (eq_div_iff hk).mpr
  rw [add_mul,div_mul_cancel₀ _ hk,one_mul,←add_assoc,CharTwo.add_self_eq_zero,zero_add]

theorem direction_sum_fixed {m : ℕ} {u v : K}
    (hu : u^(2^m)=u+1) (hv : v^(2^m)=v+1) : (u+v)^(2^m)=u+v := by
  rw [add_pow_char_pow,hu,hv]
  calc
    u+1+(v+1)=u+v+(1+1) := by ring
    _ = u+v := by rw [CharTwo.add_self_eq_zero,add_zero]

end

section



theorem direction_derivative_of_restriction {K : Type*} [Field K] [CharP K 2] {m d : ℕ}
    (rest : ∀ a : K, a^(2^m)=a → a^d=a⁻¹) {u v : K}
    (hu : u^(2^m)=u+1) (hv : v^(2^m)=v+1) (hne : u≠v) :
    (u/(u+v)+1)^d+(u/(u+v))^d=directionSecant d u v := by
  rw [direction_scaled_partner hne,div_pow,div_pow,rest _ (direction_sum_fixed hu hv)]
  unfold directionSecant
  simp only [div_eq_mul_inv,inv_inv]
  ring

theorem direction_edge_code_distinct : ∀ (r : Fin 3) (b : Bool),
    (directionEdgeCode r b).1≠(directionEdgeCode r b).2 := by decide +kernel

end

section

variable {K : Type*} [Field K]
variable [CharP K 2]

theorem ncard_differenceFiber_le_diffUnif (n d : ℕ) (a b : GaloisField 2 n)
    (ha : a ≠ 0) :
    (differenceFiber d a b).ncard ≤ OMA.S_oeis_a401119.diffUnif n d := by
  unfold OMA.S_oeis_a401119.diffUnif
  apply le_csSup
  · refine ⟨Nat.card (GaloisField 2 n), ?_⟩
    rintro m ⟨u, hu, v, rfl⟩
    exact Set.ncard_le_card _
  · exact ⟨a, ha, b, rfl⟩

end

section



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

end

end MathFleet.W23.A401119
