import SingerFiniteMargin

namespace W91.BoseFiniteMargin

open W91.SingerCyclicLags W91.SingerGapProfile W91.SingerFiniteMargin

private theorem no_antipodal {k M : ℕ} [NeZero k] [NeZero M] {p : ZMod k → ZMod M}
    (hp : ordered p) (hs : IsSidon (Set.range p)) (hk : 1<k) (i : ZMod k) :
    2*distance p i 1≠M := by
  intro he
  have hadd : distance p i 1+distance p i 1=M := by omega
  have hz : ((distance p i 1+distance p i 1:ℕ):ZMod M)=0 := by
    rw [hadd]
    exact ZMod.natCast_self M
  have hg : (distance p i 1:ZMod M)=p (i+1)-p i := ZMod.natCast_zmod_val _
  rw [Nat.cast_add,hg] at hz
  have hpair : p (i+1)+p (i+1)=p i+p i := by linear_combination hz
  have heq := hs _ ⟨i+1,rfl⟩ _ ⟨i,rfl⟩ _ ⟨i+1,rfl⟩ _ ⟨i,rfl⟩ hpair
  have hpi : p (i+1)=p i := heq.elim And.left And.left
  have hgap : distance p i 1=0 := by simp only [distance,Nat.cast_one,hpi,sub_self,ZMod.val_zero]
  have hl := (distance_bounds hp i (j := 1) (by decide) hk).1
  omega

/-- A Bose ruler represents every distance through q/2 because the omitted
nonzero residues are multiples of q+1. This finite spacing estimate requires
only that short-distance coverage property and the Sidon property. -/
theorem bose_finite {q : ℕ} [NeZero q] [NeZero (q^2-1)] (hq : 2<q) (hhi : q≤10000000)
    {p : ZMod q → ZMod (q^2-1)} (hp : ordered p) (hs : IsSidon (Set.range p))
    (hrep : ∀ d, 0<d → d≤q/2 → ∃ i b : ZMod q, p (b+1)=p i+(d:ZMod (q^2-1))) :
    ∃ i, 15001*(q^2-1)<10000*q*distance p i 1 := by
  classical
  obtain ⟨i,_,hmax⟩ := Finset.exists_max_image Finset.univ (fun j => distance p j 1) Finset.univ_nonempty
  let G := distance p i 1
  have hcap (j : ZMod q) : distance p j 1≤G := hmax j (Finset.mem_univ _)
  have hbase := W91.SingerElementaryInterval.constant_cap hp hs (by omega) G hcap
  refine ⟨i,?_⟩
  change 15001*(q^2-1)<10000*q*G
  by_cases small : q=3
  · subst q
    have hne : 2*G≠3^2-1 := no_antipodal hp hs (by decide) i
    omega
  let m := q/2
  let B := G+1-q
  let Q := lowMass p B
  have hm : 2≤m := by dsimp [m]; omega
  have hmhi : m≤5000000 := by dsimp [m]; omega
  have hband : q≤2*m+1 := by dsimp [m]; omega
  have hfloor : 2*m≤q := by dsimp [m]; omega
  have hqs : 2*q≤q^2 := by nlinarith only [Nat.mul_le_mul_left q (show 2≤q by omega)]
  have hqs1 : 1≤q^2 := by omega
  have hq1 : 1≤q := by omega
  have hmag : q^2-1+1=q^2 := Nat.sub_add_cancel hqs1
  have hB : m+1≤B := by
    by_contra! low
    dsimp only [B,m] at low
    have he : 2*(G+1)≤3*q := by omega
    have hu := Nat.mul_le_mul_left q he
    nlinarith only [hbase,hu,hmag,hq]
  have hQ := represented_margin hp m B hm hmhi (by omega) hB hrep
  have hp0 : q^2-1+5000*(q-1)≤(2*m)^2+5002*(2*m) := by
    have hu := Nat.pow_le_pow_left hband 2
    have hv := Nat.mul_le_mul_left 5000 (show q-1≤2*m by omega)
    nlinarith only [hu,hv,hmag]
  have hmN : q^2-1+5000*(q-1)<10000*Q := hp0.trans_lt hQ
  have hcN : 2*((q^2-1)+Q)+q*(q-1) ≤ 2*(q*G) :=
    cap_with_profile hp hs (by omega) G hcap
  have hcZ : 2*(((q^2-1:ℕ):ℤ)+Q)+(q:ℤ)*((q-1:ℕ):ℤ) ≤ 2*((q:ℤ)*G) := by
    exact_mod_cast hcN
  have hmZ : ((q^2-1:ℕ):ℤ)+5000*((q-1:ℕ):ℤ)<10000*(Q:ℤ) := by exact_mod_cast hmN
  have hMcast : ((q^2-1:ℕ):ℤ)=(q:ℤ)^2-1 := by
    rw [Nat.cast_sub hqs1,Nat.cast_pow,Nat.cast_one]
  have hqcast : ((q-1:ℕ):ℤ)=(q:ℤ)-1 := by rw [Nat.cast_sub hq1,Nat.cast_one]
  rw [hMcast,hqcast] at hcZ hmZ
  have hz := W91.UniformSpacingBridge.bose_of_count (q := (q:ℤ)) (Q := (Q:ℤ)) (G := (G:ℤ))
    (by nlinarith only [hcZ]) (by nlinarith only [hmZ])
  have out : 15001*((q^2-1:ℕ):ℤ) < 10000*(q:ℤ)*G := by
    rw [hMcast]
    nlinarith only [hz]
  exact_mod_cast out

end W91.BoseFiniteMargin
