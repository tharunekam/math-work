import ModularGapReduction
import ModularGapCoordinates
import ModularGapClassifier
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace A154258.ModularGap.Cyclic

open Nat A154258.ModularGap.Arithmetic A154258.ModularGap.Bands
open A154258.ModularGap.Classifier A154258.ModularGap.Reduction

def z (i : ℕ) : ℤ := fib i
def lo (k : ℕ) : ℤ := z (2*k-1)+z (k-2)^2
def hi (k : ℕ) : ℤ := z (2*k-1)+z (k-1)^2

theorem cast_band {M x a b : ℕ} (h : inside M x a b) : bounded (M:ℤ) (x:ℤ) (a:ℤ) (b:ℤ) := by
  constructor
  · exact_mod_cast h.1
  · exact_mod_cast h.2

theorem cast_sq_band {M i a b : ℕ} (h : inside M (fib i^2) a b) :
    bounded (M:ℤ) (z i^2) (a:ℤ) (b:ℤ) := by
  simpa only [z,Nat.cast_pow] using cast_band h

theorem linear_band_at {l : ℕ} (hl : 11≤l) :
    bounded (z l) (z (l-1)) 6179 6182 ∧ bounded (z l) (z (l-2)) 3818 3821 ∧
    bounded (z l) (z (l-3)) 2358 2364 ∧ bounded (z l) (z (l-4)) 1454 1463 ∧
    bounded (z l) (z (l-5)) 895 910 := by
  obtain ⟨a,b,c,d,e,_⟩ := ordinary_bands (l-11)
  have h0 : l-11+11=l := by omega
  have h1 : l-11+10=l-1 := by omega
  have h2 : l-11+9=l-2 := by omega
  have h3 : l-11+8=l-3 := by omega
  have h4 : l-11+7=l-4 := by omega
  have h5 : l-11+6=l-5 := by omega
  rw [h0,h1] at a
  rw [h0,h2] at b
  rw [h0,h3] at c
  rw [h0,h4] at d
  rw [h0,h5] at e
  exact ⟨cast_band a,cast_band b,cast_band c,cast_band d,cast_band e⟩

theorem tail_band {l i : ℕ} (hl : 11≤l) (hi : i≤l-5) : bounded (z l) (z i) 0 910 := by
  have h := (linear_band_at hl).2.2.2.2
  have hm : z i ≤ z (l-5) := by unfold z; exact_mod_cast Nat.fib_mono hi
  have hp : 0 ≤ z i := Int.natCast_nonneg _
  unfold bounded at *
  omega

theorem ordinary_option {l i : ℕ} (hl : 11≤l) (hi : i<l) :
    z i=z (l-1) ∨ z i=z (l-2) ∨ z i=z (l-3) ∨ z i=z (l-4) ∨ bounded (z l) (z i) 0 910 := by
  have ho : i=l-1 ∨ i=l-2 ∨ i=l-3 ∨ i=l-4 ∨ i≤l-5 := by omega
  rcases ho with h|h|h|h|h
  · exact Or.inl (congrArg z h)
  · exact Or.inr (Or.inl (congrArg z h))
  · exact Or.inr (Or.inr (Or.inl (congrArg z h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (congrArg z h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (tail_band hl h))))

theorem choice_even {k i : ℕ} {u : Bool} (hk : 11≤k) (hi : i<2*k) (hp : u=false → i%2=0) :
    let l:=2*k
    let x:=signed u (z i)
    x=z (l-1) ∨ x=z (l-2) ∨ x=z (l-3) ∨ x=z (l-4) ∨ x= -z (l-2) ∨
      x= -z (l-4) ∨ bounded (z l) x (-910) 910 := by
  dsimp only
  have ho : i=2*k-1 ∨ i=2*k-2 ∨ i=2*k-3 ∨ i=2*k-4 ∨ i≤2*k-5 := by omega
  cases u with
  | true =>
    change z i=z (2*k-1) ∨ z i=z (2*k-2) ∨ z i=z (2*k-3) ∨ z i=z (2*k-4) ∨
      z i= -z (2*k-2) ∨ z i= -z (2*k-4) ∨ bounded (z (2*k)) (z i) (-910) 910
    rcases ho with h|h|h|h|h
    · simp [h]
    · simp [h]
    · simp [h]
    · simp [h]
    · have hx := tail_band (l:=2*k) (by omega) h
      have hm : 0≤z (2*k) := Int.natCast_nonneg _
      unfold bounded at *
      omega
  | false =>
    change -z i=z (2*k-1) ∨ -z i=z (2*k-2) ∨ -z i=z (2*k-3) ∨ -z i=z (2*k-4) ∨
      -z i= -z (2*k-2) ∨ -z i= -z (2*k-4) ∨ bounded (z (2*k)) (-z i) (-910) 910
    have he := hp rfl
    rcases ho with h|h|h|h|h
    · omega
    · simp [h]
    · omega
    · simp [h]
    · have hx := tail_band (l:=2*k) (by omega) h
      have hm : 0≤z (2*k) := Int.natCast_nonneg _
      unfold bounded at *
      omega

theorem odd_bands_at {k : ℕ} (hk : 11≤k) :
    bounded (z (2*k+1)) (z k^2) 2760 2768 ∧
    bounded (z (2*k+1)) (z (k-1)^2) 1052 1060 ∧
    bounded (z (2*k+1)) (z (k-2)^2) 400 408 ∧
    ∀ j ≤ k-3, bounded (z (2*k+1)) (z j^2) 0 157 := by
  obtain ⟨a,b,c,d⟩ := odd_square_bands (k-11)
  have h0 : k-11+11=k := by omega
  have h1 : k-11+10=k-1 := by omega
  have h2 : k-11+9=k-2 := by omega
  have h3 : k-11+8=k-3 := by omega
  rw [h0] at a
  rw [h0,h1] at b
  rw [h0,h2] at c
  rw [h0,h3] at d
  exact ⟨cast_sq_band a,cast_sq_band b,cast_sq_band c,fun j hj=>cast_sq_band (d j hj)⟩

theorem even_bands_at {k : ℕ} (hk : 11≤k) :
    bounded (z (2*k)) (z k^2) 4468 4476 ∧
    bounded (z (2*k)) (z (k-1)^2) 1704 1712 ∧
    bounded (z (2*k)) (z (k-2)^2) 648 657 ∧
    ∀ j ≤ k-3, bounded (z (2*k)) (z j^2) 0 253 := by
  obtain ⟨a,b,c,d⟩ := even_square_bands (k-11)
  have h0 : k-11+11=k := by omega
  have h1 : k-11+10=k-1 := by omega
  have h2 : k-11+9=k-2 := by omega
  have h3 : k-11+8=k-3 := by omega
  rw [h0] at a
  rw [h0,h1] at b
  rw [h0,h2] at c
  rw [h0,h3] at d
  exact ⟨cast_sq_band a,cast_sq_band b,cast_sq_band c,fun j hj=>cast_sq_band (d j hj)⟩

theorem square_option {k j : ℕ} {M last : ℤ} (hj : j≤k)
    (ht : ∀ j ≤ k-3, bounded M (z j^2) 0 last) :
    z j^2=z k^2 ∨ z j^2=z (k-1)^2 ∨ z j^2=z (k-2)^2 ∨ bounded M (z j^2) 0 last := by
  have ho : j=k ∨ j=k-1 ∨ j=k-2 ∨ j≤k-3 := by omega
  rcases ho with h|h|h|h
  · exact Or.inl (by rw [h])
  · exact Or.inr (Or.inl (by rw [h]))
  · exact Or.inr (Or.inr (Or.inl (by rw [h])))
  · exact Or.inr (Or.inr (Or.inr (ht j h)))

private theorem z_recur (n : ℕ) : z (n+2)=z n+z (n+1) := cast_fib_succ_succ ℤ n

private theorem common_endpoint {k : ℕ} (hk : 3≤k) : z (2*k-3)+z k^2=lo k := by
  have h := common_lower (k-3)
  unfold lower at h
  rw [show 2*(k-3)+3=2*k-3 by omega,show k-3+3=k by omega,
      show 2*(k-3)+5=2*k-1 by omega,show k-3+1=k-2 by omega] at h
  unfold lo z
  exact_mod_cast h

private theorem signed_cast {M : ℕ} (u : Bool) (v : ℤ) :
    ((signed u v : ℤ):ZMod M)=signed u (v:ZMod M) := by cases u <;> simp [signed]

private theorem normalize_odd {k s t : ℕ} :
    ∃ i < 2*k+1, ∃ j ≤ k, ∃ u v : Bool, shift (2*k+1) s t =
      signed u (fib i:Residue (2*k+1)) + signed v ((fib j:Residue (2*k+1))^2) := by
  obtain ⟨i,hi,j,hj,u,v,h⟩ := all_odd_shifts k s t
  rcases lt_or_eq_of_le hi with hlt|rfl
  · exact ⟨i,hlt,j,hj,u,v,h⟩
  · have hz : (fib (2*k+1):Residue (2*k+1))=0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_refl _)
    exact ⟨0,by omega,j,hj,u,v,by simpa only [Nat.fib_zero,Nat.cast_zero,hz] using h⟩

private theorem normalize_even {k s t : ℕ} (hk : 0<k) :
    ∃ i < 2*k, ∃ j ≤ k, ∃ u : Bool, (u=false → i%2=0) ∧
      shift (2*k) s t = signed u (fib i:Residue (2*k)) + (fib j:Residue (2*k))^2 := by
  obtain ⟨i,hi,j,hj,u,hp,h⟩ := all_even_shifts k s t hk
  rcases lt_or_eq_of_le hi with hlt|rfl
  · exact ⟨i,hlt,j,hj,u,hp,h⟩
  · have hz : (fib (2*k):Residue (2*k))=0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_refl _)
    exact ⟨0,by omega,j,hj,u,by simp,by simpa only [Nat.fib_zero,Nat.cast_zero,hz] using h⟩

theorem odd_exact_window {k s t : ℕ} (hk : 11≤k) (r : ℤ)
    (hw : bounded (z (2*k+1)) r 4200 4900)
    (hr : (r:Residue (2*k+1)) = shift (2*k+1) s t) : r=lo k ∨ r=hi k := by
  let l:=2*k+1
  have hl : 11≤l := by dsimp [l]; omega
  obtain ⟨i,ih,j,jh,u,v,raw⟩ := normalize_odd (k:=k) (s:=s) (t:=t)
  have hmod : r ≡ signed u (z i)+signed v (z j^2) [ZMOD z l] := by
    apply (ZMod.intCast_eq_intCast_iff _ _ (fib l)).mp
    simpa only [Int.cast_add,signed_cast,Int.cast_pow,z,Int.cast_natCast] using hr.trans raw
  obtain ⟨a1,a2,a3,a4,_⟩ := linear_band_at hl
  obtain ⟨b0,b1,b2,bt⟩ := odd_bands_at hk
  have hsign : signed u (z i)+signed v (z j^2)=z i+z j^2 ∨
      signed u (z i)+signed v (z j^2)=z i-z j^2 ∨
      signed u (z i)+signed v (z j^2)= -z i+z j^2 ∨
      signed u (z i)+signed v (z j^2)= -z i-z j^2 := by
    cases u <;> cases v <;> simp [signed,sub_eq_add_neg]
  have hm : 0<z l := by
    have hp := Nat.fib_pos.mpr (by omega : 0<l)
    unfold z
    exact_mod_cast hp
  have rec1 := z_recur (l-2)
  rw [show l-2+2=l by omega,show l-2+1=l-1 by omega] at rec1
  have rec2 := z_recur (l-3)
  rw [show l-3+2=l-1 by omega,show l-3+1=l-2 by omega] at rec2
  have id2 : l-2=2*k-1 := by dsimp [l]; omega
  have id4 : l-4=2*k-3 := by dsimp [l]; omega
  have hz := Nat.fib_two_mul_add_one (k-1)
  rw [show 2*(k-1)+1=l-2 by dsimp [l]; omega,show k-1+1=k by omega] at hz
  have bsum : z (l-2)=z k^2+z (k-1)^2 := by unfold z; exact_mod_cast hz
  have lower4 : z (l-4)+z k^2=lo k := by rw [id4]; exact common_endpoint (by omega)
  have lower2 : z (l-2)+z (k-2)^2=lo k := by simp only [id2,lo]
  have upper2 : z (l-2)+z (k-1)^2=hi k := by simp only [id2,hi]
  exact odd_window hm a1 a2 a3 a4 b0 b1 b2 (by omega) lower4 lower2 upper2 (by omega)
    (ordinary_option hl ih) (square_option jh bt) hsign hw hmod

theorem even_exact_window {k s t : ℕ} (hk : 11≤k) (r : ℤ)
    (hw : bounded (z (2*k)) r 6800 7920)
    (hr : (r:Residue (2*k)) = shift (2*k) s t) : r=lo k ∨ r=hi k := by
  let l:=2*k
  have hl : 11≤l := by dsimp [l]; omega
  obtain ⟨i,ih,j,jh,u,hp,raw⟩ := normalize_even (k:=k) (s:=s) (t:=t) (by omega)
  have hmod : r ≡ signed u (z i)+z j^2 [ZMOD z l] := by
    apply (ZMod.intCast_eq_intCast_iff _ _ (fib l)).mp
    simpa only [Int.cast_add,signed_cast,Int.cast_pow,z,Int.cast_natCast] using hr.trans raw
  obtain ⟨a1,a2,a3,a4,_⟩ := linear_band_at hl
  obtain ⟨b0,b1,b2,bt⟩ := even_bands_at hk
  have hm : 0<z l := by
    have hpos := Nat.fib_pos.mpr (by omega : 0<l)
    unfold z
    exact_mod_cast hpos
  have rec1 := z_recur (l-2)
  rw [show l-2+2=l by omega,show l-2+1=l-1 by omega] at rec1
  have hlow : z (l-3)+z k^2=lo k := common_endpoint (by omega)
  exact even_window hm a1 a2 a3 a4 b0 b1 b2 (by omega) rfl hlow rfl
    (choice_even hk ih hp) (square_option jh bt) hw hmod

#print axioms odd_exact_window
#print axioms even_exact_window

end A154258.ModularGap.Cyclic
