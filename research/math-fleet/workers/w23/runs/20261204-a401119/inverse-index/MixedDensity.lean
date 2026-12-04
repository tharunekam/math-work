import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.MixedCircleCriterion
import Mathlib

namespace MathFleet.W23.A401119

theorem density_bound_of_group_projection {A B G H : Type*} [Group G] [Group H]
    [Fintype A] [Fintype B] [Fintype G] [Fintype H] (f : G →* H)
    (hf : Function.Surjective f) (u : A → G) (hu : Function.Injective u)
    (v : B → H) (p : A → B) (hp : ∀ x, f (u x) = v (p x)) :
    Fintype.card A * Fintype.card H ≤ Fintype.card B * Fintype.card G := by
  classical
  let lift : H → G := fun h => (hf h).choose
  have hl (h : H) : f (lift h) = h := (hf h).choose_spec
  let g : A × H → B × G := fun z => (p z.1, u z.1 * lift z.2)
  have hgi : Function.Injective g := by
    rintro ⟨x,h⟩ ⟨y,k⟩ he
    have hxy : p x = p y := congrArg Prod.fst he
    have hmul : u x * lift h = u y * lift k := congrArg Prod.snd he
    have ha := congrArg f hmul
    rw [map_mul,map_mul,hp x,hp y,hxy,hl h,hl k] at ha
    have hh : h = k := mul_left_cancel ha
    subst k
    have hx : x = y := hu (mul_right_cancel hmul)
    subst y
    rfl
  simpa only [Fintype.card_prod] using Fintype.card_le_of_injective g hgi

noncomputable def densityCandidates (n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (2^n-2)).filter
    (fun d => Nat.gcd d (2^n-1) = 1 ∧ diffUnif n d = 4)

/-
The slope is -d=1+2H modulo the circle order when d+1=(2^m-1)H.
This finite set counts actual normalized slopes represented by powers
of differential uniformity at most four, not the entire exponent set.
-/
noncomputable def mixedNormalizedSlopes (m : ℕ) : Finset (ZMod (2^m+1))ˣ := by
  classical
  exact Finset.univ.filter (fun s => ∃ d H : ℕ,
    d+1=(2^m-1)*H ∧ (s : ZMod (2^m+1))=((2*H+1 : ℕ) : ZMod (2^m+1)) ∧
      OMA.S_oeis_a401119.diffUnif (m+m) d≤4)

theorem mixed_thirtythree_dvd (j : ℕ) : 33 ∣ 2^(10*j+5)+1 := by
  induction j with
  | zero => decide
  | succ j ih =>
    obtain ⟨k,hk⟩:=ih
    refine ⟨1024*k-31,?_⟩
    rw [show 10*(j+1)+5=(10*j+5)+10 by omega,pow_add]
    have h : 2^10=1024 := by decide
    rw [h]
    omega

theorem mixed_thirtythree_six {m d H : ℕ} (hm : 0 < m)
    (h33 : 33∣2^m+1) (hd : d+1=(2^m-1)*H) (hr : H%33=11 ∨ H%33=21) :
    6≤OMA.S_oeis_a401119.diffUnif (m+m) d := by
  have d3 : 3∣2^m+1 := (by decide : 3∣33).trans h33
  have d11 : 11∣2^m+1 := (by decide : 11∣33).trans h33
  have gd {a x : ℕ} (ha : 1 < a) (dx : a∣x) (dn : a∣2^m+1) :
      1 < Nat.gcd x (2^m+1) := by
    have pos:=Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_right x (2^m+1)) (Nat.succ_pos _)
    exact lt_of_lt_of_le ha (Nat.le_of_dvd pos (Nat.dvd_gcd dx dn))
  rcases hr with h|h
  · exact mixed_gcd_six hm hd (gd (by decide : 1 < 11) (by omega) d11)
      (gd (by decide : 1 < 3) (by omega) d3)
  · exact mixed_gcd_six hm hd (gd (by decide : 1 < 3) (by omega) d3)
      (gd (by decide : 1 < 11) (by omega) d11)

def mixedGoodThirtythree : Finset (ZMod 33)ˣ :=
  Finset.univ.filter (fun z => (z : ZMod 33)≠10 ∧ (z : ZMod 33)≠23)

theorem mixedGoodThirtythree_card : mixedGoodThirtythree.card=18 := by decide +kernel

theorem mixed_relative_density_nine_tenths {m : ℕ} (hm : 0 < m) (hD : 33∣2^m+1) :
    10*(mixedNormalizedSlopes m).card ≤ 9*Nat.totient (2^m+1) := by
  classical
  let f:=ZMod.unitsMap hD
  let good:=mixedGoodThirtythree
  have count : good.card=18 := mixedGoodThirtythree_card
  have hmem (s : ↥(mixedNormalizedSlopes m)) : f s.val ∈ good := by
    obtain ⟨d,H,hd,hs,hδ⟩:∃ d H : ℕ, d+1=(2^m-1)*H ∧
        (s.val : ZMod (2^m+1))=((2*H+1:ℕ):ZMod (2^m+1)) ∧ OMA.S_oeis_a401119.diffUnif (m+m) d≤4 :=
      (Finset.mem_filter.mp s.property).2
    have fc : (f s.val : ZMod 33)=((2*H+1:ℕ):ZMod 33) := by
      dsimp only [f]
      rw [ZMod.unitsMap_val,hs,ZMod.cast_natCast hD]
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    have neq {a : ℕ} (bad : (2*H+1)%33=a%33 → H%33=11 ∨ H%33=21) :
        (f s.val : ZMod 33)≠(a:ZMod 33) := by
      intro e
      have v:=congrArg ZMod.val (fc.symm.trans e)
      simp only [ZMod.val_natCast] at v
      have du:=mixed_thirtythree_six hm hD hd (bad v)
      omega
    exact ⟨neq (a:=10) (fun h => by omega),neq (a:=23) (fun h => by omega)⟩
  let p : ↥(mixedNormalizedSlopes m) → ↥good := fun s => ⟨f s.val,hmem s⟩
  have bound:=density_bound_of_group_projection f (ZMod.unitsMap_surjective hD)
    (fun s : ↥(mixedNormalizedSlopes m) => s.val) Subtype.val_injective
    (fun s : ↥good=>s.val) p (fun _ => rfl)
  have h20 : Nat.totient 33=20 := by decide
  simp only [Fintype.card_coe,count,ZMod.card_units_eq_totient,h20] at bound
  omega

theorem mixed_relative_density_five_mod_ten (j : ℕ) :
    10*(mixedNormalizedSlopes (10*j+5)).card ≤ 9*Nat.totient (2^(10*j+5)+1) :=
  mixed_relative_density_nine_tenths (by omega) (mixed_thirtythree_dvd j)

end MathFleet.W23.A401119
