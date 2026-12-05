import FiniteSidonSpacing
import EmptyArcLift
import PrimePowerEmptyArc
import PrimePowerIntervals
import UniformSpacingBridge

/-! Convert an actual clockwise spacing to a full integer Sidon ruler. -/

open scoped BigOperators

namespace W91.CyclicGapInterval

open W91.SingerCyclicLags W91.FiniteSidonSpacing

variable {k M : ℕ} [NeZero k] [NeZero M]

/-- Every other label lies at least the first gap away along the clockwise arc.
This works both across residue zero and away from it. -/
theorem no_mark_inside {p : ZMod k → ZMod M} (hp : ordered p) (i : ZMod k)
    (d : ℕ) (hd₀ : 0 < d) (hd : d < distance p i 1) :
    p i+(d:ZMod M) ∉ Set.range p := by
  rintro ⟨u,hu⟩
  let j := (u-i).val
  have hj : j < k := (u-i).val_lt
  have hidx : i+(j:ZMod k)=u := by
    dsimp [j]
    rw [ZMod.natCast_zmod_val,add_comm,sub_add_cancel]
  have hdM : d < M := hd.trans (ZMod.val_lt _)
  have hnat : distance p i j=d := by
    unfold distance
    rw [hidx,hu,add_comm (p i) (d:ZMod M),add_sub_cancel_right,ZMod.val_natCast_of_lt hdM]
  have hj₀ : 0 < j := by
    by_contra! h
    have hz : j=0 := by omega
    rw [hz] at hnat
    simp [distance] at hnat
    omega
  have hfirst : distance p i 1 ≤ distance p i j := by
    rw [distance_eq_sum_gaps hp i j hj]
    have hh := Finset.single_le_sum (f := fun h : ℕ => distance p (i+(h:ZMod k)) 1)
      (fun h _ => Nat.zero_le _) (Finset.mem_range.mpr hj₀)
    simpa only [Nat.cast_zero,add_zero] using hh
  omega

/-- A spacing of G sites contains G−1 strictly interior, hence unoccupied,
sites. The complement translates to [1,M−(G−1)], retaining both marked ends. -/
theorem crop_at_gap (S : Finset (ZMod M)) (hs : IsSidon (S : Set (ZMod M)))
    {p : ZMod k → ZMod M} (hp : ordered p) (he : Set.range p=(S : Set (ZMod M)))
    (i : ZMod k) :
    S.card ≤ Finset.maxSidonSubsetCard (Finset.Icc 1 (M-(distance p i 1-1))) := by
  let G := distance p i 1
  have hGM : G < M := ZMod.val_lt _
  apply W38.SingerWindows.full_ruler_from_empty_arc S hs (G-1) (by omega) (p i+1)
  intro h hh hmem
  have hempty := no_mark_inside hp i (h+1) (by omega) (by change h+1<G; omega)
  apply hempty
  rw [he]
  have ht : (p i+1)+(h:ZMod M)=p i+((h+1:ℕ):ZMod M) := by
    rw [Nat.cast_add,Nat.cast_one,add_assoc,add_comm (1:ZMod M)]
  rwa [← ht]

/-- The strict ratio supplies a floor of empty sites, with no extra lost endpoint. -/
theorem ratio_crop (S : Finset (ZMod M)) (hc : S.card=k) (hs : IsSidon (S : Set (ZMod M)))
    {p : ZMod k → ZMod M} (hp : ordered p) (he : Set.range p=(S : Set (ZMod M)))
    (i : ZMod k) (h : 15001*M < 10000*k*distance p i 1) :
    k ≤ Finset.maxSidonSubsetCard (Finset.Icc 1 (M-15001*M/(10000*k))) := by
  have hn : 0 < 10000*k := Nat.mul_pos (by decide) (NeZero.pos k)
  have hfloor : 15001*M/(10000*k) < distance p i 1 :=
    (Nat.div_lt_iff_lt_mul hn).mpr (by simpa only [Nat.mul_comm (distance p i 1)] using h)
  have hcrop := crop_at_gap S hs hp he i
  rw [hc] at hcrop
  exact hcrop.trans (W38.PrimePowerIntervals.max_interval_mono (by omega))

/-- The upstream Erdős–30 function h is definitionally this maximum on [1,N]. -/
theorem finite_interval (S : Finset (ZMod M)) (hc : S.card=k) (hs : IsSidon (S : Set (ZMod M)))
    (hk : 9 < k) (hsize : M ≤ k^2) (hmean : 10000000*k ≤ M) :
    k ≤ Finset.maxSidonSubsetCard (Finset.Icc 1 (M-15001*M/(10000*k))) := by
  obtain ⟨p,hp,he,i,h⟩ := finite_sidon_gap S hc hs hk hsize hmean
  exact ratio_crop S hc hs hp he i h

/-- The exact finite Singer counting certificate also supplies the crop. -/
theorem singer_count_crop {r : ℕ} (S : Finset (ZMod M)) (hc : S.card=r+1)
    (hs : IsSidon (S : Set (ZMod M))) {p : ZMod (r+1) → ZMod M}
    (hp : ordered p) (he : Set.range p=(S : Set (ZMod M))) (i : ZMod (r+1))
    (hM : (M:ℤ)=(r:ℤ)*r+r+1) (Q : ℤ)
    (hcount : 2*(((r:ℤ)*r+r+1)+Q)+(r:ℤ)*(r+1) ≤ 2*((r:ℤ)+1)*(distance p i 1:ℤ))
    (hmargin : (r:ℤ)*r+r+1+5000 < 10000*Q) :
    r+1 ≤ Finset.maxSidonSubsetCard (Finset.Icc 1 (M-15001*M/(10000*(r+1)))) := by
  have hZ : (15001:ℤ)*(M:ℤ) < 10000*((r:ℤ)+1)*(distance p i 1:ℤ) := by
    rw [hM]
    exact W91.UniformSpacingBridge.singer_of_count hcount hmargin
  exact ratio_crop S hc hs hp he i (by exact_mod_cast hZ)

/-- The exact finite Bose counting certificate supplies the same crop. -/
theorem bose_count_crop (S : Finset (ZMod M)) (hc : S.card=k)
    (hs : IsSidon (S : Set (ZMod M))) {p : ZMod k → ZMod M}
    (hp : ordered p) (he : Set.range p=(S : Set (ZMod M))) (i : ZMod k)
    (hM : (M:ℤ)=(k:ℤ)*k-1) (Q : ℤ)
    (hcount : 2*(((k:ℤ)*k-1)+Q)+(k:ℤ)*(k-1) ≤ 2*(k:ℤ)*(distance p i 1:ℤ))
    (hmargin : (k:ℤ)*k-1+5000*(k-1) < 10000*Q) :
    k ≤ Finset.maxSidonSubsetCard (Finset.Icc 1 (M-15001*M/(10000*k))) := by
  have hZ : (15001:ℤ)*(M:ℤ) < 10000*(k:ℤ)*(distance p i 1:ℤ) := by
    rw [hM]
    exact W91.UniformSpacingBridge.bose_of_count hcount hmargin
  exact ratio_crop S hc hs hp he i (by exact_mod_cast hZ)

/-- A supplied Singer ruler has the interval bound at every sufficiently large order. -/
theorem singer_large (r : ℕ) (hr : 10000000 ≤ r)
    (S : Finset (ZMod (r*r+r+1))) (hc : S.card=r+1)
    (hs : IsSidon (S : Set (ZMod (r*r+r+1)))) :
    r+1 ≤ Finset.maxSidonSubsetCard
      (Finset.Icc 1 ((r*r+r+1)-15001*(r*r+r+1)/(10000*(r+1)))) := by
  apply finite_interval S hc hs (by omega)
  · nlinarith
  · calc
      10000000*(r+1) ≤ r*(r+1) := Nat.mul_le_mul_right (r+1) hr
      _ ≤ r*r+r+1 := by nlinarith

/-- The actual large prime-power Bose ruler, independently of any prescribed orientation. -/
theorem bose_large (p e : ℕ) (hp : p.Prime) (he : e≠0) (hq : 10000001 ≤ p^e) :
    p^e ≤ Finset.maxSidonSubsetCard
      (Finset.Icc 1 (((p^e)^2-1)-15001*((p^e)^2-1)/(10000*(p^e)))) := by
  let q := p^e
  let v := q^2-1
  have hq' : 10000001 ≤ q := hq
  have hqpos : 0 < q := by omega
  have hm : 10000000*q ≤ v := by
    have hh := Nat.mul_le_mul_right q hq'
    dsimp [v]
    rw [pow_two]
    omega
  let : NeZero q := ⟨hqpos.ne'⟩
  let : NeZero v := ⟨by have := Nat.mul_pos (by decide : 0<10000000) hqpos; omega⟩
  obtain ⟨S,hs,hc,_⟩ := W38.BoseFourierRuler.prime_power_ruler p e v hp he (by change 2<q; omega) rfl
  exact finite_interval S (k := q) hc hs (by omega) (Nat.sub_le _ _) hm

/-- The existing prime-power square-predecessor construction implies this
integer bound at every Bose order q>2, including the whole smaller range. -/
theorem bose_all_orders (p e : ℕ) (hp : p.Prime) (he : e≠0) (hq : 2 < p^e) :
    p^e ≤ Finset.maxSidonSubsetCard
      (Finset.Icc 1 (((p^e)^2-1)-15001*((p^e)^2-1)/(10000*(p^e)))) := by
  let q := p^e
  have hq' : 2 < q := hq
  apply (W38.PrimePowerEmptyArc.prime_power_square_predecessor p e hp he hq).trans
  apply W38.PrimePowerIntervals.max_interval_mono
  change (q-1)^2 ≤ q^2-1-15001*(q^2-1)/(10000*q)
  have hfactor : 15001*q < 10000*(2*q-1) := by omega
  have hprod : 15001*(q^2-1)<(2*q-1)*(10000*q) := by
    calc
      15001*(q^2-1) ≤ 15001*q^2 := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ = (15001*q)*q := by ring
      _ < (10000*(2*q-1))*q := Nat.mul_lt_mul_of_pos_right hfactor (by omega)
      _ = _ := by ring
  have hfloor := (Nat.div_lt_iff_lt_mul (Nat.mul_pos (by decide : 0<10000) (by omega : 0<q))).mpr hprod
  have hsq : (q-1)^2+2*(q-1)=q^2-1 := by
    obtain ⟨u,hu⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q≠0)
    simp only [hu,Nat.succ_sub_one,Nat.succ_eq_add_one,add_sq,one_pow,mul_one,Nat.add_sub_cancel]
  omega

/-- Concrete crop and the sharper existing endpoint for the same marks. -/
theorem two_pow_24 :
    16777216 ≤ Finset.maxSidonSubsetCard (Finset.Icc 1 281474951543154) ∧
    16777216 ≤ Finset.maxSidonSubsetCard (Finset.Icc 1 281474943156225) := by
  constructor
  · convert bose_large 2 24 (by decide) (by decide) (by decide) using 1 <;> norm_num
  · convert W38.PrimePowerEmptyArc.prime_power_square_predecessor 2 24 (by decide) (by decide)
      (by decide) using 1 <;> norm_num

end W91.CyclicGapInterval
