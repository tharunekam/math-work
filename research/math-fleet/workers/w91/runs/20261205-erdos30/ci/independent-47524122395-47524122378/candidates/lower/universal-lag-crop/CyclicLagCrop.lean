import SingerCyclicLags
import CanonicalLindstrom
import PrimePowerIntervals
import WindowApplication

/-! A variable-size integer crop of a cyclic Sidon ruler, with a distinct-lag saving. -/

open scoped BigOperators

namespace W91.CyclicLagCrop

open W91.SingerCyclicLags

/-- The endpoint includes both marks of the selected arc. Natural subtraction
gives endpoint one for a single mark. -/
def endpoint (k M m : ℕ) : ℕ := (2*(m-1)*M-k*(k-1))/(2*k)+1

/-- The m marks from a fixed anchor through its (m−1)st successor all fit in
the interval of their directed distance plus one, including the wrap at zero. -/
theorem block_at {k M : ℕ} [NeZero k] [NeZero M]
    (S : Finset (ZMod M)) (hS : IsSidon (S : Set (ZMod M)))
    {p : ZMod k → ZMod M} (hp : ordered p) (hr : Set.range p=(S : Set (ZMod M)))
    (i : ZMod k) (j : ℕ) (hj : j<k) :
    j+1 ≤ Finset.maxSidonSubsetCard (Finset.Icc 1 (distance p i j+1)) := by
  classical
  let f (a : ℕ) := distance p i a
  have hL : distance p i j+1 ≤ M := Nat.succ_le_of_lt (ZMod.val_lt _)
  have hcount := W38.WindowOscillation.window_count_le_extremum S hS (distance p i j+1) hL (p i)
  apply le_trans _ hcount
  rw [← Finset.card_range (j+1)]
  apply Finset.card_le_card_of_injOn f
  · intro a ha
    have haj : a ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have hle : f a ≤ distance p i j := by
      change distance p i a ≤ distance p i j
      rw [distance_eq_sum_gaps hp i a (haj.trans_lt hj),distance_eq_sum_gaps hp i j hj]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono haj) (fun _ _ _ => Nat.zero_le _)
    have hmem : p (i+(a:ZMod k)) ∈ S := by
      change p (i+(a:ZMod k)) ∈ (S : Set (ZMod M))
      rw [← hr]
      exact ⟨_,rfl⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle),?_⟩
    change p i + ((p (i+(a:ZMod k))-p i).val : ZMod M) ∈ S
    rw [ZMod.natCast_zmod_val,add_comm,sub_add_cancel]
    exact hmem
  · intro a ha b hb he
    have ha' : a < k := (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)).trans_lt hj
    have hb' : b < k := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)).trans_lt hj
    have hdiff : p (i+(a:ZMod k))-p i=p (i+(b:ZMod k))-p i := ZMod.val_injective M he
    have hl : p (i+(a:ZMod k))=p (i+(b:ZMod k)) := by
      simpa only [sub_add_cancel] using congrArg (fun x => x+p i) hdiff
    have heq : (a:ZMod k)=(b:ZMod k) := add_left_cancel (label_injective hp hl)
    simpa only [ZMod.val_natCast_of_lt ha',ZMod.val_natCast_of_lt hb'] using congrArg ZMod.val heq

/-- For a fixed nonzero lag the k distances are distinct. Shifting their
minimum to one bounds their sum from below by the kth triangular number. -/
theorem short_lag {k M : ℕ} [NeZero k] [NeZero M]
    {p : ZMod k → ZMod M} (hp : ordered p) (hs : IsSidon (Set.range p))
    (j : ℕ) (hj : 0<j) (hjk : j<k) :
    ∃ i, 2*k*distance p i j+k*(k-1) ≤ 2*j*M := by
  classical
  let g (i : ZMod k) := distance p i j
  obtain ⟨i,_,hmin⟩ := Finset.exists_min_image Finset.univ g Finset.univ_nonempty
  have hle (v : ZMod k) : g i ≤ g v := hmin v (Finset.mem_univ _)
  let a : Fin j := ⟨j-1,by omega⟩
  have ha : a.val+1=j := by dsimp only [a]; omega
  have hg : Function.Injective g := by
    intro u v h
    have h' : distance p u (a.val+1)=distance p v (a.val+1) := by
      rw [ha]
      exact h
    exact congrArg Prod.fst (show (u,a)=(v,a) from lag_injective hp hs j hjk h')
  let f (v : ZMod k) := g v + 1 - g i
  have hf : Function.Injective f := by
    intro u v h
    apply hg
    have hu := hle u
    have hv := hle v
    dsimp only [f] at h
    omega
  have htri := W91.CanonicalLindstrom.sum_ge_tri (Finset.univ.image f) (fun x hx => by
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hx
    have hv := hle v
    dsimp only [f]
    omega)
  rw [Finset.card_image_of_injective _ hf,Finset.card_univ,ZMod.card,
    Finset.sum_image (fun _ _ _ _ h => hf h)] at htri
  have hsum : (∑ v : ZMod k, f v) + k*g i = j*M+k := calc
    _ = ∑ v : ZMod k, (f v+g i) := by
      simp [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul]
    _ = ∑ v : ZMod k, (g v+1) := Finset.sum_congr rfl (fun v _ => by
      have hv := hle v
      dsimp only [f]
      omega)
    _ = j*M+k := by
      rw [Finset.sum_add_distrib]
      change (∑ v : ZMod k, distance p v j)+(∑ _v : ZMod k, 1)=j*M+k
      rw [sum_distance hp j hjk]
      simp [Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul,mul_one]
  have hk : k-1+1=k := by have := NeZero.pos k; omega
  have hprod : k*(k-1)+k=k*k := by
    calc
      _ = k*((k-1)+1) := by ring
      _ = k*k := by rw [hk]
  refine ⟨i,?_⟩
  change 2*k*g i+k*(k-1) ≤ 2*j*M
  nlinarith only [htri,hsum,hprod]

/-- Any m up to the size of an arbitrary cyclic Sidon set has an ordinary
integer ruler with the specified endpoint. -/
theorem of_modular {k M : ℕ} [NeZero M]
    (S : Finset (ZMod M)) (hS : IsSidon (S : Set (ZMod M))) (hc : S.card=k)
    (m : ℕ) (hm : 0<m) (hmax : m≤k) :
    m ≤ Finset.maxSidonSubsetCard (Finset.Icc 1 (endpoint k M m)) := by
  letI : NeZero k := ⟨by omega⟩
  obtain ⟨p,hp,hr⟩ := exists_ordered_labels S hc
  by_cases h1 : m=1
  · subst m
    simpa [endpoint,distance] using block_at S hS hp hr (0:ZMod k) 0 (NeZero.pos k)
  have hs : IsSidon (Set.range p) := by rwa [hr]
  obtain ⟨i,hi⟩ := short_lag hp hs (m-1) (by omega) (by omega)
  have hmul : distance p i (m-1)*(2*k) + k*(k-1) ≤ 2*(m-1)*M := by
    simpa only [Nat.mul_comm (distance p i (m-1)) (2*k)] using hi
  have hd : distance p i (m-1) ≤ (2*(m-1)*M - k*(k-1))/(2*k) := by
    apply (Nat.le_div_iff_mul_le (Nat.mul_pos (by decide : 0<2) (hm.trans_le hmax))).2
    omega
  have hb := block_at S hS hp hr i (m-1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1≤m)] at hb
  exact hb.trans (W38.PrimePowerIntervals.max_interval_mono (Nat.add_le_add_right hd 1))

/-- The cyclic group may be supplied in its original arithmetic presentation. -/
theorem of_add_cyclic {G : Type*} [AddCommGroup G] [Fintype G] [IsAddCyclic G]
    (S : Finset G) (hs : IsSidon (S : Set G)) {k : ℕ} (hc : S.card=k)
    (m : ℕ) (hm : 0<m) (hmax : m≤k) :
    m ≤ Finset.maxSidonSubsetCard (Finset.Icc 1 (endpoint k (Nat.card G) m)) := by
  classical
  letI : NeZero (Nat.card G) := ⟨Nat.card_pos.ne'⟩
  let e : G ≃+ ZMod (Nat.card G) := (zmodAddCyclicAddEquiv (G := G) inferInstance).symm
  let A := S.image e
  have hA : IsSidon (A : Set (ZMod (Nat.card G))) := by
    intro a ha c hc' b hb d hd he
    obtain ⟨a0,ha0,rfl⟩ := Finset.mem_image.mp (show a ∈ A from ha)
    obtain ⟨c0,hc0,rfl⟩ := Finset.mem_image.mp (show c ∈ A from hc')
    obtain ⟨b0,hb0,rfl⟩ := Finset.mem_image.mp (show b ∈ A from hb)
    obtain ⟨d0,hd0,rfl⟩ := Finset.mem_image.mp (show d ∈ A from hd)
    have heq : a0+b0=c0+d0 := e.injective (by simpa only [map_add] using he)
    rcases hs a0 ha0 c0 hc0 b0 hb0 d0 hd0 heq with h | h
    · exact Or.inl ⟨congrArg e h.1,congrArg e h.2⟩
    · exact Or.inr ⟨congrArg e h.1,congrArg e h.2⟩
  exact of_modular A hA ((Finset.card_image_of_injective S e.injective).trans hc) m hm hmax

/-- Every finite field supplies all crop cardinalities up to its full order. -/
theorem of_field (F : Type*) [Field F] [Finite F] (p : ℕ) [Fact p.Prime] [CharP F p]
    (m : ℕ) (hm : 0<m) (hmax : m≤Nat.card F) :
    m ≤ Finset.maxSidonSubsetCard (Finset.Icc 1 (endpoint (Nat.card F) ((Nat.card F)^2-1) m)) := by
  classical
  letI : Fintype (FiniteField.Extension F p 2) := Fintype.ofFinite _
  obtain ⟨hG,S,_,hs,hc⟩ := W38.BoseChowlaField.quadratic_ruler_data F p
  simpa only [hG] using of_add_cyclic S hs hc m hm hmax

/-- The two-sided prime-power transfer applies to the upper prime-power
neighbor as well as orders that are squares or higher powers. -/
theorem of_prime_power {q : ℕ} (hq : IsPrimePow q) (m : ℕ) (hm : 0<m) (hmax : m≤q) :
    m ≤ Finset.maxSidonSubsetCard (Finset.Icc 1 (endpoint q (q^2-1) m)) := by
  obtain ⟨p,e,hp,he,rfl⟩ := hq
  letI : Fact p.Prime := ⟨Nat.prime_iff.mpr hp⟩
  have hcard := GaloisField.card p e (by omega : e≠0)
  simpa only [hcard] using of_field (GaloisField p e) p m hm (by simpa only [hcard] using hmax)


/-- The one-sided use of a prime-power order above n loses only its distance
from n, even when the preceding prime power is far below n. -/
theorem successor_square {n q : ℕ} (hq : IsPrimePow q) (hn : 0<n) (hnq : n<q) (hnear : q<2*n) :
    2*n-q+1 ≤ Finset.maxSidonSubsetCard (Finset.Icc 1 (n^2)) := by
  let j := 2*n-q
  let d := q-n
  have hj : 0<j := by dsimp only [j]; omega
  have hm : j+1≤q := by dsimp only [j]; omega
  have hb := of_prime_power hq (j+1) (by omega) hm
  have hqpos : 0<q := hn.trans hnq
  have hless : q^2-1 < q^2 := Nat.sub_lt (by positivity) (by decide)
  have hcut : endpoint q (q^2-1) (j+1) ≤ j*q := by
    unfold endpoint
    rw [Nat.add_sub_cancel]
    apply Nat.succ_le_of_lt
    apply (Nat.div_lt_iff_lt_mul (Nat.mul_pos (by decide : 0<2) hqpos)).2
    calc
      2*j*(q^2-1)-q*(q-1) ≤ 2*j*(q^2-1) := Nat.sub_le _ _
      _ < 2*j*q^2 := Nat.mul_lt_mul_of_pos_left hless (by positivity)
      _ = j*q*(2*q) := by ring
  have hq' : j+2*d=q := by dsimp only [j,d]; omega
  have hn' : j+d=n := by dsimp only [j,d]; omega
  have hprod : j*q≤n^2 := calc
    _ ≤ j*q+d^2 := Nat.le_add_right _ _
    _ = n^2 := by rw [← hq',← hn']; ring
  exact hb.trans (W38.PrimePowerIntervals.max_interval_mono (hcut.trans hprod))

private theorem square_surplus {q : ℕ} (hq : IsPrimePow q) :
    q+1 ≤ Finset.maxSidonSubsetCard (Finset.Icc 1 (q^2)) := by
  obtain ⟨p,e,hp,he,rfl⟩ := hq
  exact W38.BoseChowlaField.primePower_square_lower p e (Nat.prime_iff.mpr hp) (by omega)

/-- Both sides of a prime-power gap can be used at every intermediate square. -/
theorem two_sided_square {p n q : ℕ} (hp : IsPrimePow p) (hq : IsPrimePow q)
    (hpn : p≤n) (hnq : n≤q) :
    max (p+1) (2*n-q+1) ≤ Finset.maxSidonSubsetCard (Finset.Icc 1 (n^2)) := by
  have hleft := (square_surplus hp).trans
    (W38.PrimePowerIntervals.max_interval_mono (Nat.pow_le_pow_left hpn 2))
  apply max_le hleft
  by_cases he : n=q
  · subst q
    exact (show 2*n-n+1≤n+1 by omega).trans (square_surplus hq)
  by_cases hnear : q<2*n
  · exact successor_square hq (by have := hp.two_le; omega) (by omega) hnear
  · exact (show 2*n-q+1≤p+1 by omega).trans hleft

/-- Any actual square deficit excludes all prime powers in the symmetric
interval of that radius. Both inequalities allow their endpoints. -/
theorem deficit_excludes_order {n d q : ℕ} (hn : 2≤n)
    (hdef : Finset.maxSidonSubsetCard (Finset.Icc 1 (n^2))+d≤n)
    (hl : n≤q+d) (hr : q≤n+d) : ¬ IsPrimePow q := by
  intro hq
  by_cases hqn : q≤n
  · have h := (square_surplus hq).trans
      (W38.PrimePowerIntervals.max_interval_mono (Nat.pow_le_pow_left hqn 2))
    omega
  · have htwo : IsPrimePow 2 :=
      ⟨2,1,Nat.prime_iff.mp Nat.prime_two,by decide,by decide⟩
    have h := two_sided_square htwo hq hn (by omega)
    have hright := (le_max_right (2+1) (2*n-q+1)).trans h
    omega

end W91.CyclicLagCrop
