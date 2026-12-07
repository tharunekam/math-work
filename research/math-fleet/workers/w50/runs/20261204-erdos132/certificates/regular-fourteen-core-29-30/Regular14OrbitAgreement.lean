import Regular14PhysicalRows

namespace Erdos132.RegularFourteenOrbitAgreement

open RegularFourteenOffsets RegularFourteenPinSound RegularFourteenRows RegularFourteenPhysicalRows
open RegularFourteenDoubleRing AmbientTripledBanks AmbientTrace PhysicalOddSpokes OddGridAxis
open scoped Classical

private noncomputable def C (v : Bool) : Finset ℂ := (coefficientsR v).image Complex.ofReal

private theorem power_coeff (v : Bool) (z : ℂ) (h : z∈C v) :
    ∃s : ℂ,s^28=1 ∧ z=s+s⁻¹ := by
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
  exact ⟨direction v i.val,(mem_grid (by decide : 0<28)).mp (dir_root v i.val),(trace_code v i).symm⟩

private theorem as_bank (v : Bool) (b r : ℝ) (hr : r∈P v b) :
    (r:ℂ)∈bank (C v) (1+(b:ℂ)^2) (-(b:ℂ)) := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hr
  let x := H v*value generator (RegularFourteenCoreCounts.vAt v i.val)
  have h : x∈coefficientsR v := Finset.mem_image_of_mem _ (Finset.mem_univ i)
  refine Finset.mem_image.mpr ⟨(x:ℂ),Finset.mem_image_of_mem _ h,?_⟩
  change 1+(b:ℂ)^2+(-(b:ℂ))*(x:ℂ)=(spokeLength v b i.val:ℂ)
  dsimp [x,spokeLength]
  push_cast
  ring

theorem distinct_radii (v w : Bool) {b c : ℝ} (bn : b≠0) (cn : c≠0) (diff : b^2≠c^2) :
    (P v b∩P w c).card≤3 := by
  classical
  let S := P v b∩P w c
  have sub : S.image Complex.ofReal⊆bank (C v) (1+(b:ℂ)^2) (-(b:ℂ))∩
      bank (C w) (1+(c:ℂ)^2) (-(c:ℂ)) := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨u,t⟩ := Finset.mem_inter.mp hx
    exact Finset.mem_inter.mpr ⟨as_bank v b x u,as_bank w c x t⟩
  have shift : (1:ℂ)+(b:ℂ)^2≠1+(c:ℂ)^2 := by
    intro e
    exact diff (by exact_mod_cast add_left_cancel e)
  have cover := physical28 prim28 (C v) (C w) (power_coeff v) (power_coeff w)
    (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr bn)) (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr cn)) shift
  have total := (Finset.card_le_card sub).trans cover
  rwa [Finset.card_image_of_injective _ Complex.ofReal_injective] at total

private theorem half_turn : omega28^14=(-1:ℂ) := by
  have square : (omega28^14)^2=1 := by rw [←pow_mul];exact prim28.pow_eq_one
  have neq : omega28^14≠1 := by
    intro e
    exact (by decide : ¬28∣14) (prim28.dvd_of_pow_eq_one e)
  have p : (omega28^14-1)*(omega28^14+1)=0 := by linear_combination square
  have z := (mul_eq_zero.mp p).resolve_left (sub_ne_zero.mpr neq)
  linear_combination z

theorem character (v : Bool) (i : ℕ) : (direction v i)^14=if v then (-1:ℂ) else 1 := by
  unfold direction
  rw [pow_add,mul_pow]
  have first := (mem_grid (by decide : 0<14)).mp (even_root i)
  rw [first,one_mul]
  cases v <;> simp [bit,half_turn]

private theorem trace_class {s t : ℂ} (sn : s≠0) (tn : t≠0) (trace : trc s=trc t ∨ trc s= -trc t)
    (sign : t^14=1 ∨ t^14= -1) : s^14=t^14 := by
  have self : (t^14)⁻¹=t^14 := by rcases sign with e|e <;> rw [e] <;> norm_num
  rcases trace with eq|eq
  · rcases trace_fiber sn tn eq with h|h
    · rw [h]
    · rw [h,inv_pow,self]
  · have eq' : trc s=trc (-t) := by rw [eq];simp [trc]
    have even : (-t)^14=t^14 := (show Even 14 from ⟨7,rfl⟩).neg_pow t
    rcases trace_fiber sn (neg_ne_zero.mpr tn) eq' with h|h
    · rw [h,even]
    · rw [h,inv_pow,even,self]

theorem same_parity {v w : Bool} {b c : ℝ} (bn : b≠0) (radius : b^2=c^2)
    (shared : (P v b∩P w c).Nonempty) : v=w := by
  obtain ⟨d,hd⟩ := shared
  obtain ⟨p,q⟩ := Finset.mem_inter.mp hd
  obtain ⟨i,_,ei⟩ := Finset.mem_image.mp p
  obtain ⟨j,_,ej⟩ := Finset.mem_image.mp q
  let x := direction v i.val
  let y := direction w j.val
  let u := H v*value generator (RegularFourteenCoreCounts.vAt v i.val)
  let t := H w*value generator (RegularFourteenCoreCounts.vAt w j.val)
  have eq : b*u=c*t := by
    unfold spokeLength at ei ej
    dsimp [u,t]
    linear_combination -ei+ej+radius
  have signed : b=c ∨ b= -c := by
    have fact : (b-c)*(b+c)=0 := by linear_combination radius
    rcases mul_eq_zero.mp fact with h|h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (by linear_combination h)
  have et : trc x=trc y ∨ trc x= -trc y := by
    change trc (direction v i.val)=trc (direction w j.val) ∨ trc (direction v i.val)= -trc (direction w j.val)
    rw [trace_code,trace_code]
    change (u:ℂ)=(t:ℂ) ∨ (u:ℂ)= -(t:ℂ)
    rcases signed with same|same
    · left
      exact congrArg Complex.ofReal (mul_left_cancel₀ bn (by simpa [←same] using eq))
    · right
      have e : c= -b := by linear_combination same
      have h : u= -t := mul_left_cancel₀ bn (by rw [e] at eq;linear_combination eq)
      exact_mod_cast h
  have xn := nonzero_of_unit (unit_of_root (by decide : 28≠0) ((mem_grid (by decide : 0<28)).mp (dir_root v i.val)))
  have yn := nonzero_of_unit (unit_of_root (by decide : 28≠0) ((mem_grid (by decide : 0<28)).mp (dir_root w j.val)))
  have ySign : y^14=1 ∨ y^14= -1 := by
    change (direction w j.val)^14=1 ∨ (direction w j.val)^14= -1
    rw [character]
    cases w <;> simp
  have fin := trace_class xn yn et ySign
  change (direction v i.val)^14=(direction w j.val)^14 at fin
  rw [character,character] at fin
  cases v <;> cases w <;> norm_num at fin ⊢

theorem agree (D : Finset ℝ) (v w : Bool) (b c : ℝ) (bn : b≠0) (cn : c≠0)
    (newB : 6≤(P v b\O).card) (newC : 6≤(P w c\O).card)
    (o : O⊆D) (p : P v b⊆D) (q : P w c⊆D) (cap : D.card≤14) : b^2=c^2 ∧ v=w := by
  classical
  have room : (D\O).card≤7 := by rw [Finset.card_sdiff_of_subset o,oCard];omega
  let U := P v b\O
  let V := P w c\O
  have span : U∪V⊆D\O := by
    intro x hx
    rcases Finset.mem_union.mp hx with h|h
    · obtain ⟨b,old⟩ := Finset.mem_sdiff.mp h
      exact Finset.mem_sdiff.mpr ⟨p b,old⟩
    · obtain ⟨c,old⟩ := Finset.mem_sdiff.mp h
      exact Finset.mem_sdiff.mpr ⟨q c,old⟩
  have inside : U∩V⊆P v b∩P w c := by
    intro x hx
    obtain ⟨l,r⟩ := Finset.mem_inter.mp hx
    exact Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp l).1,(Finset.mem_sdiff.mp r).1⟩
  have balance := Finset.card_union_add_card_inter U V
  have s := (Finset.card_le_card span).trans room
  have i := Finset.card_le_card inside
  change 6≤U.card at newB
  change 6≤V.card at newC
  have shared : 5≤(P v b∩P w c).card := by omega
  have radius : b^2=c^2 := by
    by_contra h
    have bound := distinct_radii v w bn cn h
    omega
  exact ⟨radius,same_parity bn radius (Finset.card_pos.mp (by omega))⟩

#print axioms distinct_radii
#print axioms character
#print axioms same_parity
#print axioms agree

end Erdos132.RegularFourteenOrbitAgreement
