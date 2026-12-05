import BoseCoveredSpacing

/-! Lift short cyclic differences across a certified empty window to ordinary
positive differences of one interval Sidon set. -/

namespace W91.BoseIntegerCoverage

open W91.SingerCyclicLags

/-- In a Sidon set, a positive difference has at most one starting point. -/
theorem start_unique {B : Finset ℕ} (hs : IsSidon (B : Set ℕ)) {d a b : ℕ}
    (hd : 0<d) (ha : a∈B ∧ a+d∈B) (hb : b∈B ∧ b+d∈B) : a=b := by
  rcases hs (a+d) ha.2 (b+d) hb.2 b hb.1 a ha.1 (by omega) with h|h <;> omega

/-- Cutting away L consecutive empty sites preserves all represented positive
differences at most L as ordinary positive distances, on one and the same lift. -/
theorem crop_short_distances {M L : ℕ} [NeZero M] (S : Finset (ZMod M))
    (hs : IsSidon (S : Set (ZMod M))) (t : ZMod M)
    (hgap : ∀ i : ℕ, i<L → t+(i:ZMod M)∉S) :
    ∃ B : Finset ℕ, IsSidon (B : Set ℕ) ∧ B.card=S.card ∧ B⊆Finset.Icc 1 (M-L) ∧
      ∀ d : ℕ, 0<d → d≤L → ((∃ x∈S, ∃ y∈S, x-y=(d:ZMod M)) ↔
        ∃! b : ℕ, b∈B ∧ b+d∈B) := by
  classical
  let j (x : ZMod M) := (x-t).val-L
  let f (x : ZMod M) := j x+1
  let B := S.image f
  have hlo (x : ZMod M) (hx : x∈S) : L≤(x-t).val := by
    by_contra! h
    apply hgap _ h
    rwa [ZMod.natCast_zmod_val,add_comm,sub_add_cancel]
  have hcoord (x : ZMod M) (hx : x∈S) : ((j x : ℕ) : ZMod M)=x-t-(L:ZMod M) := by
    dsimp only [j]
    rw [Nat.cast_sub (hlo x hx),ZMod.natCast_zmod_val]
  have hlim (x : ZMod M) (hx : x∈S) : j x+L<M := by
    dsimp only [j]
    rw [Nat.sub_add_cancel (hlo x hx)]
    exact ZMod.val_lt _
  have hinj : Set.InjOn f (S : Set (ZMod M)) := by
    intro x hx y hy he
    have he' : j x=j y := Nat.add_right_cancel he
    have hcast := congrArg (fun n : ℕ => (n:ZMod M)) he'
    rw [hcoord x hx,hcoord y hy] at hcast
    have hxt : x-t=y-t := by
      simpa only [sub_add_cancel] using congrArg (fun z : ZMod M => z+(L:ZMod M)) hcast
    simpa only [sub_add_cancel] using congrArg (fun z : ZMod M => z+t) hxt
  have hB : IsSidon (B : Set ℕ) := by
    intro a ha c hc b hb d hd he
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hd
    have he' : j x+j y=j z+j w := by dsimp only [f] at he; omega
    have hcast := congrArg (fun n : ℕ => (n:ZMod M)) he'
    simp only [Nat.cast_add,hcoord x hx,hcoord y hy,hcoord z hz,hcoord w hw] at hcast
    have hsum : x+y=z+w := by
      calc
        _ = (x-t-L)+(y-t-L)+(t+t+L+L) := by abel
        _ = (z-t-L)+(w-t-L)+(t+t+L+L) := by rw [hcast]
        _ = _ := by abel
    rcases hs x hx z hz y hy w hw hsum with h|h
    · exact Or.inl ⟨congrArg f h.1,congrArg f h.2⟩
    · exact Or.inr ⟨congrArg f h.1,congrArg f h.2⟩
  refine ⟨B,hB,Finset.card_image_iff.mpr hinj,?_,?_⟩
  · intro a ha
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    have hi := hlim x hx
    change j x+1∈Finset.Icc 1 (M-L)
    exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  · intro d hd hL
    constructor
    · rintro ⟨x,hx,y,hy,hxy⟩
      have hc : ((j x : ℕ) : ZMod M)=((j y+d : ℕ) : ZMod M) := by
        rw [Nat.cast_add,hcoord x hx,hcoord y hy,← hxy]
        abel
      have hx' := hlim x hx
      have hy' := hlim y hy
      have hn : j x=j y+d := by
        simpa only [ZMod.val_natCast_of_lt (show j x<M by omega),
          ZMod.val_natCast_of_lt (show j y+d<M by omega)] using congrArg ZMod.val hc
      have hfy : f y∈B := Finset.mem_image.mpr ⟨y,hy,rfl⟩
      have hfx : f y+d∈B := Finset.mem_image.mpr ⟨x,hx,by dsimp only [f]; omega⟩
      exact ⟨f y,⟨hfy,hfx⟩,fun a ha => start_unique hB hd ha ⟨hfy,hfx⟩⟩
    · rintro ⟨b,⟨hb,hbd⟩,_⟩
      obtain ⟨y,hy,hyb⟩ := Finset.mem_image.mp hb
      obtain ⟨x,hx,hxb⟩ := Finset.mem_image.mp hbd
      have hn : j x=j y+d := by dsimp only [f] at hyb hxb; omega
      have hc := congrArg (fun n : ℕ => (n:ZMod M)) hn
      simp only [Nat.cast_add,hcoord x hx,hcoord y hy] at hc
      refine ⟨x,hx,y,hy,?_⟩
      calc
        x-y = (x-t-L)-(y-t-L) := by abel
        _ = ((y-t-L)+(d:ZMod M))-(y-t-L) := by rw [hc]
        _ = _ := by abel

/-- The indexed multiples lie in the base subgroup. The opposite implication
uses annihilation by the subgroup order in BoseShortCoverage. -/
theorem base_of_index_dvd {U G : Type*} [AddCommGroup U] [AddCommGroup G] [Fintype U] [Fintype G]
    {M : ℕ} [NeZero M] (k s : ℕ) (hk : 0<k) (hM : k*s=M)
    (hU : Fintype.card U=k) (hG : Fintype.card G=M)
    (e : ZMod M ≃+ G) (f : U →+ G) (hf : Function.Injective f) (d : ℕ) (hd : s∣d) :
    ∃ u : U, e (d:ZMod M)=f u := by
  obtain ⟨i,hi,u,hu⟩ := W38.BoseEmptyWindow.cyclic_coset_cover k s hk hM hU hG e f hf (e (d:ZMod M))
  have he : e ((i+d:ℕ):ZMod M)=f u := by simpa only [Nat.cast_add,map_add] using hu
  have hsum := W91.BoseShortCoverage.index_dvd_of_base k s hk hM hU e f u (i+d) he
  have hz := (ZMod.natCast_eq_zero_iff (i+d) s).mpr hsum
  have hd0 := (ZMod.natCast_eq_zero_iff d s).mpr hd
  have hi0 : (i:ZMod s)=0 := by simpa only [Nat.cast_add,hd0,add_zero] using hz
  have hid := (ZMod.natCast_eq_zero_iff i s).mp hi0
  have hi_eq : i=0 := by
    by_contra hn
    exact (not_le_of_gt hi) (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hid)
  exact ⟨u,by simpa only [hi_eq,Nat.cast_zero,map_zero,zero_add] using hu⟩

open W38.BoseChowlaField W38.BoseRelativeDifference W91.BoseShortCoverage

private theorem small_nonmultiple {d q : ℕ} (hd : 0<d) (hu : d≤2*(q-1))
    (hne : d≠q+1) : ¬(q+1)∣d := by
  rintro ⟨r,hr⟩
  have h0 : r≠0 := by rintro rfl; simp only [Nat.mul_zero] at hr; omega
  have h1 : r≠1 := by rintro rfl; exact hne (by simpa only [Nat.mul_one] using hr)
  have htw := Nat.mul_le_mul_left (q+1) (show 2≤r by omega)
  rw [← hr] at htw
  omega

/-- The exact positive difference spectrum on the cropped image of any
chosen quadratic shifted line. -/
theorem fixed_interval {F E : Type*} [Field F] [Field E] [Algebra F E] [Fintype F] [Fintype E]
    {M : ℕ} [NeZero M] (hq : 2<Fintype.card F) (hsize : Fintype.card E=(Fintype.card F)^2)
    (hM : M=(Fintype.card F)^2-1) (e : ZMod M ≃+ Additive Eˣ)
    (θ : E) (hθ : θ∉Set.range (algebraMap F E)) :
    let q := Fintype.card F
    ∃ B : Finset ℕ, IsSidon (B : Set ℕ) ∧ B.card=q ∧ B⊆Finset.Icc 1 ((q-1)^2) ∧
      ∀ d : ℕ, 0<d → d≤2*(q-1) → ((∃! b : ℕ, b∈B ∧ b+d∈B) ↔ d≠q+1) := by
  classical
  let q := Fintype.card F
  have hq' : 2<q := hq
  let S := Finset.univ.image (fun x : F => e.symm (shifted θ hθ x))
  obtain ⟨hS,hc,cover⟩ := shifted_ruler_fixed hq hsize hM e θ hθ
  obtain ⟨t,ht⟩ := W91.BoseCoveredSpacing.window_on_image hq hsize hM e θ hθ
  obtain ⟨B,hB,hcard,hsub,hrep⟩ := crop_short_distances S hS t (L := 2*(q-1)) ht
  have hf : (q-1)*(q+1)=M := (predecessor_product q).trans hM.symm
  have hL : 2*(q-1)<M := by
    rw [← hf,Nat.mul_comm 2]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  have hsize' : M-2*(q-1)=(q-1)^2 := by
    change M=(q^2-1) at hM
    rw [hM]
    cases q with
    | zero => rfl
    | succ n =>
      simp only [Nat.succ_sub_one]
      have he : (n+1)^2=n^2+2*n+1 := by ring
      change ((n+1)^2-1)-2*n=n^2
      omega
  refine ⟨B,hB,hcard.trans hc,by simpa only [hsize'] using hsub,?_⟩
  intro d hd hbound
  constructor
  · intro hb heq
    obtain ⟨x,hx,y,hy,hxy⟩ := (hrep d hd hbound).mpr hb
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hy
    have hU : Fintype.card (Additive Fˣ)=q-1 := by rw [Fintype.card_additive,Fintype.card_units]
    have hG : Fintype.card (Additive Eˣ)=M := by rw [Fintype.card_additive,Fintype.card_units,hsize,hM]
    have hdiv : (q+1)∣d := by simpa only [heq] using dvd_refl (q+1)
    obtain ⟨u,hu⟩ := base_of_index_dvd (q-1) (q+1) (by omega) hf hU hG e
      (baseUnits F E) baseUnits_injective d hdiv
    have hab : a≠b := by
      rintro rfl
      rw [sub_self] at hxy
      have hv := congrArg ZMod.val hxy
      simp only [ZMod.val_zero,ZMod.val_natCast_of_lt (hbound.trans_lt hL)] at hv
      omega
    have he : shifted θ hθ a-shifted θ hθ b=e (d:ZMod M) := by
      simpa only [map_sub,e.apply_symm_apply] using congrArg e hxy
    exact shifted_sub_ne_base θ hθ hab u (he.trans hu)
  · intro hne
    exact (hrep d hd hbound).mp (cover d (small_nonmultiple hd hbound hne))

/-- A single q-mark interval ruler realizes all short distances exactly once
except q+1, which is absent, for each prime-power order q>2. -/
theorem prime_power_interval {q : ℕ} (hprime : IsPrimePow q) (hq : 2<q) :
    ∃ B : Finset ℕ, IsSidon (B : Set ℕ) ∧ B.card=q ∧ B⊆Finset.Icc 1 ((q-1)^2) ∧
      (∀ b∈B, b+(q+1)∉B) ∧
      ∀ d : ℕ, 0<d → d≤2*(q-1) → ((∃! b : ℕ, b∈B ∧ b+d∈B) ↔ d≠q+1) := by
  classical
  obtain ⟨p,n,hp,hn,heq⟩ := (isPrimePow_nat_iff q).mp hprime
  letI : Fact p.Prime := ⟨hp⟩
  let K := GaloisField p n
  let L := FiniteField.Extension K p 2
  letI : Fintype K := Fintype.ofFinite K
  letI : Fintype L := Fintype.ofFinite L
  have hK : Fintype.card K=q := by
    rw [← Nat.card_eq_fintype_card]
    exact (GaloisField.card p n hn.ne').trans heq
  have hL : Fintype.card L=(Fintype.card K)^2 := by
    simpa only [← Nat.card_eq_fintype_card] using FiniteField.natCard_extension K p 2
  have hM : q^2-1=(Fintype.card K)^2-1 := by rw [hK]
  have hsq : 1<q^2 := by nlinarith only [Nat.mul_le_mul (show 2≤q by omega) (show 2≤q by omega)]
  letI : NeZero (q^2-1) := ⟨by omega⟩
  have hq' : 2<Fintype.card K := by rwa [hK]
  obtain ⟨e,θ,hθ⟩ := quadratic_parameters (F := K) (E := L) hq' hL hM
  obtain ⟨B,hB,hcard,hsub,hspec⟩ := fixed_interval hq' hL hM e θ hθ
  simp only [hK] at hcard hsub hspec
  refine ⟨B,hB,hcard,hsub,?_,hspec⟩
  intro b hb hb'
  have hu : ∃! z : ℕ, z∈B ∧ z+(q+1)∈B :=
    ⟨b,⟨hb,hb'⟩,fun z hz => start_unique hB (by omega) hz ⟨hb,hb'⟩⟩
  exact ((hspec (q+1) (by omega) (by omega)).mp hu) rfl

theorem order_three_interval :
    ∃ B : Finset ℕ, IsSidon (B : Set ℕ) ∧ B.card=3 ∧ B⊆Finset.Icc 1 4 ∧
      (∀ b∈B, b+4∉B) ∧
      ∀ d : ℕ, 0<d → d≤4 → ((∃! b : ℕ, b∈B ∧ b+d∈B) ↔ d≠4) := by
  have hp : IsPrimePow 3 := (isPrimePow_nat_iff 3).mpr ⟨3,1,by decide,by decide,by decide⟩
  exact prime_power_interval hp (by decide)

end W91.BoseIntegerCoverage
