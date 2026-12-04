/- Integration after SignedDisplayRows, ScaledInitialSuffix, PureCubeCount and GridScaleSuffix. -/
open Filter
namespace OMA.CoinSignedRows489584

open OMA.S_mo_489584 OMA.CoinMaximum489584 OMA.CoinCube489584
open OMA.CoinAnalytic489584 OMA.CoinAmountCount489584

private theorem pool_info {S : Set ℕ} {p X t : ℕ} (h : t ∈ displayPool S p X) :
    t ∈ S ∧ p ∣ t ∧ t ≤ p*X := by
  obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp h
  obtain ⟨hm,hle⟩ := mem_denomPrefix.mp hs
  exact ⟨hm,⟨s,rfl⟩,Nat.mul_le_mul_left _ hle⟩

private theorem offset_info {p W b : ℕ} (hp : 0 < p) (hW : 0 < W)
    (hb : b ∈ displayOffsets p W) : 0 < b ∧ p ∣ b := by
  obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hb
  exact ⟨Nat.mul_pos hp (hW.trans_le (Finset.mem_Icc.mp hc).1),⟨c,rfl⟩⟩

private theorem card_offsets (p W : ℕ) (hW : 0 < W) :
    (displayOffsets p W).card ≤ 4*W := by
  have hs : Finset.Icc W (3*W) ⊆ Finset.range (3*W+1) :=
    fun _ h => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp h).2)
  calc
    _ ≤ (Finset.Icc W (3*W)).card := Finset.card_image_le
    _ ≤ (Finset.range (3*W+1)).card := Finset.card_le_card hs
    _ = 3*W+1 := Finset.card_range _
    _ ≤ 4*W := by omega

private theorem critical_root (M H C Y : ℕ) (hH : 0 < H) (hY : 0 < Y)
    (h : M^H ≤ C*(Y^H+1)) : M ≤ (2*C+1)*Y := by
  have hc : 2*C ≤ (2*C+1)^H :=
    (Nat.le_succ _).trans (Nat.le_self_pow (by omega : H ≠ 0) _)
  have hpos := Nat.pow_pos hY (n := H)
  apply (Nat.pow_le_pow_iff_left (by omega : H ≠ 0)).mp
  calc
    M^H ≤ C*(Y^H+1) := h
    _ ≤ C*(2*Y^H) := Nat.mul_le_mul_left _ (by omega)
    _ = (2*C)*Y^H := by ring
    _ ≤ (2*C+1)^H*Y^H := Nat.mul_le_mul_right _ hc
    _ = _ := (mul_pow _ _ _).symm

private theorem rich_budget_of_displays (p q k L C W X F E : ℕ) (hW : 0 < W)
    (m : ℕ → ℕ) (hm : ∀ b ∈ displayOffsets p W, m b ≤ L) (hx : C*W=X)
    (hgrid : (q.factorial*(8*(k-1)+1)+1)*W ≤ F)
    (hrows : F ≤ q.factorial*(∑ b ∈ displayOffsets p W,m b)+E) (he : E ≤ W) :
    X ≤ (2*C)*(((displayOffsets p W).filter (fun b => k ≤ m b)).card*L) := by
  let O := displayOffsets p W
  let mass := ∑ b ∈ O,m b
  have hmain : (8*(k-1)+1)*W ≤ mass := by
    have hs : q.factorial*((8*(k-1)+1)*W)+W ≤ q.factorial*mass+W := calc
      _ = (q.factorial*(8*(k-1)+1)+1)*W := by ring
      _ ≤ F := hgrid
      _ ≤ q.factorial*mass+E := hrows
      _ ≤ q.factorial*mass+W := Nat.add_le_add_left he _
    exact Nat.le_of_mul_le_mul_left (show q.factorial*((8*(k-1)+1)*W) ≤ q.factorial*mass by omega) (Nat.factorial_pos q)
  have wle : W ≤ mass := by
    calc
      W = 1*W := (Nat.one_mul _).symm
      _ ≤ (8*(k-1)+1)*W := Nat.mul_le_mul_right _ (by omega)
      _ ≤ mass := hmain
  have surplus : 2*((k-1)*O.card) ≤ mass := calc
    _ ≤ 2*((k-1)*(4*W)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (card_offsets p W hW))
    _ = (8*(k-1))*W := by ring
    _ ≤ (8*(k-1)+1)*W := Nat.mul_le_mul_right _ (Nat.le_succ _)
    _ ≤ mass := hmain
  exact rich_offsets_budget O m k L C X hm (hx ▸ Nat.mul_le_mul_left C wle) surplus

/-- Positive-density signed incidence along every fixed grid dilation is
incompatible with the true shortest-payment profile and critical growth. -/
theorem false_of_profile_grid {S : Set ℕ} (hu : UniqueSSR S)
    (hpos : ∀ s ∈ S, 0 < s) (R : ℕ → Multiset ℕ) (hR : ∀ n, IsShortest S n (R n))
    (p q A CM : ℕ) (hp : 0 < p) (hq : 0 < q)
    (hdiv : ∀ s ∈ S, A ≤ s → p ∣ s)
    (hprof : ∀ u t : ℕ, 0 < t → ¬∀ j : ℕ, (R (p*(u+j*t))).card < q+1)
    (hcrit : ∀ X, (denomPrefix {s | p*s ∈ S} X).card^(q+1) ≤ CM*(X+1))
    (hgrid : ∀ K : ℕ, ∃ C : ℕ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      K*(n+1) ≤ (signedDisplays {s | p*s ∈ S} q (C*(n+1)) (n+1)).card) : False := by
  classical
  let Dset : Set ℕ := {s | p*s ∈ S}
  let H := q+1
  let k := q+2
  let e := H^2+H+1
  let D := H*e
  let l := H*D+1
  let be := H^2*l
  let re := D*l
  let se := e*l*q
  let CL := l+(l.factorial*((l+1)*(l.factorial*H^l)))*p
  let CI := (A+2*CM+2)^q
  let CE := q*CL*(2*CM+1)^q
  let K := q.factorial*(8*(k-1)+1)+1
  have hH : 0 < H := by dsimp [H]; omega
  have he : 0 < e := by dsimp [e]; omega
  have hD : 0 < D := Nat.mul_pos hH he
  have hl : 0 < l := by dsimp [l]; omega
  have hbe : 0 < be := Nat.mul_pos (Nat.pow_pos hH) hl
  have hre : 0 < re := Nat.mul_pos hD hl
  have hgaps : be*(q+2)+D < re ∧ se+D*(q+1) < be*(q+1) :=
    integer_scale_exponent_gaps q l (by change H*D < H*D+1; omega)
  have herrgap : D+se < re := by
    have hlarge : H < l := by
      have hs : H ≤ H*D := by
        simpa only [Nat.mul_one] using Nat.mul_le_mul_left H (show 1 ≤ D by omega)
      change H < H*D+1
      omega
    have hdiff : D < e*l := by
      simpa only [D,Nat.mul_comm H e] using Nat.mul_lt_mul_of_pos_left hlarge he
    have heq : re = se+e*l := by dsimp [re,se,D,H]; ring
    omega
  obtain ⟨C,hC,hgridC⟩ := hgrid K
  obtain ⟨floor,hfloor⟩ := Filter.eventually_atTop.mp hgridC
  let cutoff := floor+2+2*H+(2*C)*CL+2^H*H.factorial*CI*CL^H+C*CE
  obtain ⟨z,W,hzlarge,hWlarge,hW,hXeq⟩ := exists_grid_perfect_power C re cutoff hC hre
  have hz : 0 < z := by dsimp [cutoff] at hzlarge; omega
  let X := z^re
  let Y := p*z^D
  let L := linkBudget l H Y
  let M := (denomPrefix Dset X).card
  let O := displayOffsets p W
  let m := fun b => (exactNegativePartners (displayPool S p X) R q b).card
  let rich := O.filter (fun b => k ≤ m b)
  let initial := scaledInitial R p X q
  have hY : 0 < Y := Nat.mul_pos hp (Nat.pow_pos hz)
  have hXP : p*X ≤ Y^l := by
    change p*z^(D*l) ≤ (p*z^D)^l
    rw [mul_pow, ← pow_mul]
    exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega : l ≠ 0) p)
  have hlpow : L ≤ CL*z^D := by
    have hh : l ≤ l*z^D := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left l (show 1 ≤ z^D from Nat.pow_pos hz)
    let c := l.factorial*((l+1)*(l.factorial*H^l))
    calc
      L = l+(c*p)*z^D := by dsimp only [L,linkBudget,Y,c]; ring
      _ ≤ l*z^D+(c*p)*z^D := Nat.add_le_add_right hh _
      _ = CL*z^D := by dsimp only [CL,c]; ring
  have hperf : X = (z^(e*l))^H := by
    rw [← pow_mul]
    change z^((H*e)*l) = z^((e*l)*H)
    congr 1 <;> ring
  have hmroot : M ≤ (2*CM+1)*z^(e*l) := by
    apply critical_root M H CM _ hH (Nat.pow_pos hz)
    rw [← hperf]
    exact hcrit X
  have hI : initial.card ≤ CI*z^se := by
    have hh := card_scaledInitial_at_power R (fun n => (hR n).1) p A H CM q
      (z^(e*l)) hp hH (Nat.pow_pos hz) hdiv hcrit
    rw [← hperf, ← pow_mul] at hh
    exact hh
  have herror : q*L*M^q ≤ W := by
    have hbound : q*L*M^q ≤ CE*z^(D+se) := calc
      _ ≤ q*(CL*z^D)*((2*CM+1)*z^(e*l))^q :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hlpow) (Nat.pow_le_pow_left hmroot q)
      _ = CE*z^(D+se) := by
        dsimp only [CE,se]
        rw [mul_pow (2*CM+1), pow_add z D, pow_mul z (e*l) q]
        ring
    have hcoef : C*CE < z := by dsimp [cutoff] at hzlarge; omega
    have hlt : C*(q*L*M^q) < X := calc
      _ ≤ C*(CE*z^(D+se)) := Nat.mul_le_mul_left _ hbound
      _ = (C*CE)*z^(D+se) := (Nat.mul_assoc _ _ _).symm
      _ < z*z^(D+se) := Nat.mul_lt_mul_of_pos_right hcoef (Nat.pow_pos hz)
      _ = z^(D+se+1) := by rw [pow_succ, Nat.mul_comm]
      _ ≤ z^re := Nat.pow_le_pow_right hz (by omega)
    change C*W = X at hXeq
    rw [← hXeq] at hlt
    exact Nat.le_of_mul_le_mul_left hlt.le hC
  have hmany : K*W ≤ (signedDisplays Dset q X W).card := by
    have ht : floor ≤ W-1 := by dsimp [cutoff] at hWlarge; omega
    have hh := hfloor (W-1) ht
    rw [show W-1+1=W by omega,hXeq] at hh
    exact hh
  obtain ⟨hrows,hrowcap⟩ := signedDisplays_and_row_cap hu hpos R hR p H q l X W Y hp hq
    (by change q < q+1; omega) hl hW hY hXP hprof
  have hN : z^re ≤ (2*C)*(rich.card*L) :=
    rich_budget_of_displays p q k L C W X _ _ hW m hrowcap hXeq hmany hrows herror
  have hscale : 2*(q+1) ≤ z^be := by
    have ha : 2*H ≤ z := by dsimp [cutoff] at hzlarge; omega
    exact ha.trans (Nat.le_self_pow (by omega : be ≠ 0) z)
  apply false_of_integer_cube_bounds q z se D be re initial.card L rich.card CI CL (2*C)
    hgaps.1 hgaps.2 hscale (by dsimp [cutoff] at hzlarge; omega)
    (by change 2^H*H.factorial*CI*CL^H < z; dsimp [cutoff] at hzlarge; omega) hI hlpow hN
  intro hrich
  have hBk : k ≤ z^be := by dsimp [k]; omega
  have hbX : z^be ≤ X := by
    have hbe' : be ≤ be*(q+2) := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left be (show 1 ≤ q+2 by omega)
    exact Nat.pow_le_pow_right hz (by omega)
  have hbU : z^be ≤ (k*(p*X)+1)*(p*X+1) := by
    have hpx : X ≤ p*X := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right X hp
    have hu : p*X+1 ≤ (k*(p*X)+1)*(p*X+1) := by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right (p*X+1) (show 1 ≤ k*(p*X)+1 by omega)
    exact hbX.trans (hpx.trans ((Nat.le_succ _).trans hu))
  have hrichO (b : ℕ) (hb : b ∈ rich) : b ∈ O := (Finset.mem_filter.mp hb).1
  have hh := pure_rich_offsets_shadow_bound hu hpos R hR p H q k (z^be) l (p*X) Y
    (by change q < q+1; omega) (by dsimp [k]; omega) hBk hbU hl hY hXP hprof
    (displayPool S p X) rich initial (fun _ hb => pool_info hb)
    (fun b hb => offset_info hp hW (hrichO b hb))
    (fun _ hb => (Finset.mem_filter.mp hb).2) (fun b hb s hs => by
      have ha := Finset.mem_filter.mp hs
      have hm := pool_info ha.1
      have hd := offset_info hp hW (hrichO b hb)
      exact mem_scaledInitial hp hm.2.1 hd.2 hm.2.2 ha.2.2.le) hrich
  have hk : k-1=q+1 := by dsimp [k]; omega
  simpa only [hk] using hh

end OMA.CoinSignedRows489584

#print axioms OMA.CoinSignedRows489584.false_of_profile_grid
