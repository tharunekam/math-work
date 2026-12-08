import lemmas.PrimitiveCrtCoordinates
import lemmas.PrimitiveNormSurjectivity

/-! Simultaneous congruences on `T + x² + y²`, including a given represented
progression and any finite family of odd-prime-power unit targets. -/
namespace SunBaseNine
open SunPrimitiveCrtCoordinates PrimitiveSelector

structure NormConstraint (T : Nat) where
  modulus : Nat
  target : Nat
  a : Int
  b : Int
  positive : 0 < modulus
  localNorm : (modulus : Int) ∣ (target : Int) - (T : Int) - (a^2+b^2)

/-- A known pair of natural coordinates also supplies the signed root condition
when the target is an arbitrary representative of its residue class. -/
theorem represented_target_roots {m t T x y : Nat}
    (h : (T+x^2+y^2)%m=t%m) :
    ∃ a b : Int, (m:Int) ∣ (t:Int)-((T:Int)+a^2+b^2) := by
  refine ⟨x,y,Int.dvd_iff_emod_eq_zero.mpr (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp ?_)⟩
  have eq := congrArg (fun v : Nat => (v:Int)) h.symm
  simpa only [Int.natCast_emod,Int.natCast_pow,Int.natCast_add] using eq

/-- A prime-level test on the target is sufficient at every positive power. -/
theorem prime_power_target_roots {p t T : Nat} (prime : PrimeByDivisors p)
    (odd : p%2=1) (separate : t%p ≠ T%p) (k : Nat) :
    ∃ x y : Int, ((p^(k+1) : Nat):Int) ∣ (t:Int)-((T:Int)+x^2+y^2) := by
  have unit : ¬(p:Int) ∣ (t:Int)-(T:Int) := by
    intro hd
    have eq := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.dvd_iff_emod_eq_zero.mp hd)
    apply separate
    apply Int.ofNat_inj.mp
    simpa only [Int.natCast_emod] using eq
  obtain ⟨x,y,h⟩ := binaryNormPrimePower prime odd ((t:Int)-(T:Int)) unit k
  refine ⟨x,y,?_⟩
  rw [Int.natCast_pow,show (t:Int)-((T:Int)+x^2+y^2)=(t:Int)-(T:Int)-(x^2+y^2) by omega]
  exact h

def NormConstraint.coord {T : Nat} (r : NormConstraint T) : Residue :=
  ⟨r.modulus,r.a,r.b⟩

private theorem coprimeProd {m : Nat} (ms : List Nat)
    (h : ∀ s ∈ ms, m.Coprime s) : m.Coprime ms.prod := by
  induction ms with
  | nil => exact Nat.coprime_one_right _
  | cons a ms ih =>
    exact (h a List.mem_cons_self).mul_right (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)))

private theorem normSystem {T : Nat} (rs : List (NormConstraint T))
    (pair : (rs.map NormConstraint.modulus).Pairwise Nat.Coprime) :
    CoprimeSystem ((rs.map NormConstraint.modulus).prod : Int) (rs.map NormConstraint.coord) := by
  induction rs with
  | nil => exact CoprimeSystem.nil
  | cons r rs ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp pair
    have step := add_coprime _ r.modulus _ r.a r.b (ih tail) r.positive (coprimeProd _ head).symm
    simpa only [List.map_cons,List.prod_cons,Int.natCast_mul,Int.mul_comm,NormConstraint.coord]
      using step

/-- The two natural coordinates lie in the chosen rectangle of side length
exactly the product of the local moduli. -/
theorem realize_constraints {T : Nat} (rs : List (NormConstraint T))
    (pair : (rs.map NormConstraint.modulus).Pairwise Nat.Coprime) (B : Nat) :
    ∃ x y : Nat, B ≤ x ∧ x < B+(rs.map NormConstraint.modulus).prod ∧
      y < (rs.map NormConstraint.modulus).prod ∧
      ∀ r ∈ rs, (T+x^2+y^2)%r.modulus = r.target%r.modulus := by
  obtain ⟨x,y,hlo,hhi,hy,fit⟩ := bounded_naturals (normSystem rs pair) B
  refine ⟨x,y,hlo,hhi,hy,?_⟩
  intro r hr
  have compatible := fit r.coord (List.mem_map.mpr ⟨r,hr,rfl⟩)
  have div := norm_preserved (t:=(r.target:Int)-(T:Int)) compatible r.localNorm
  change (r.modulus:Int) ∣ (r.target:Int)-(T:Int)-((x:Int)^2+(y:Int)^2) at div
  have rearrange : (r.target:Int)-((T:Int)+(x:Int)^2+(y:Int)^2) =
      (r.target:Int)-(T:Int)-((x:Int)^2+(y:Int)^2) := by omega
  rw [← rearrange] at div
  have eq := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.dvd_iff_emod_eq_zero.mp div)
  apply Int.ofNat_inj.mp
  simpa only [Int.natCast_emod,Int.natCast_add,Int.natCast_pow] using eq.symm

private theorem growth (t : Nat) : 6*4^(t+3) < 9^(t+3) := by
  induction t with
  | zero => decide
  | succ t ih =>
    change 6*4^((t+3)+1) < 9^((t+3)+1)
    simp only [Nat.pow_succ _ (t+3)]
    omega

/-- Once the fixed translation is at most `4^E`, the same representatives
produce a value below `9^E`, while the lower bound grows with `E`. -/
theorem realize_below_nine {T E : Nat} (rs : List (NormConstraint T))
    (pair : (rs.map NormConstraint.modulus).Pairwise Nat.Coprime)
    (budget : (rs.map NormConstraint.modulus).prod < 2^E) (large : 3 ≤ E)
    (offset : T ≤ 4^E) :
    ∃ x y : Nat, 2^E ≤ x ∧ x < 2^E+(rs.map NormConstraint.modulus).prod ∧
      y < (rs.map NormConstraint.modulus).prod ∧
      4^E ≤ T+x^2+y^2 ∧ T+x^2+y^2 < 9^E ∧
      ∀ r ∈ rs, (T+x^2+y^2)%r.modulus = r.target%r.modulus := by
  obtain ⟨x,y,hx,hxx,hy,fit⟩ := realize_constraints rs pair (2^E)
  have ident : (2^E)^2 = 4^E := by rw [← Nat.pow_mul,Nat.mul_comm E 2,Nat.pow_mul]
  have lo := Nat.pow_le_pow_left hx 2
  have upperX := Nat.pow_le_pow_left (show x ≤ 2*(2^E) by omega) 2
  have upperY := Nat.pow_le_pow_left (show y ≤ 2^E by omega) 2
  rw [Nat.mul_pow,ident] at upperX
  rw [ident] at lo upperY
  have grow := growth (E-3)
  rw [show E-3+3=E by omega] at grow
  exact ⟨x,y,hx,hxx,hy,by omega,by omega,fit⟩

private theorem chooseConstraints (T : Nat) (rs : List (Nat × Nat))
    (pos : ∀ r ∈ rs, 0 < r.1)
    (roots : ∀ r ∈ rs, ∃ x y : Int, (r.1:Int) ∣ (r.2:Int) - ((T:Int)+x^2+y^2)) :
    ∃ cs : List (NormConstraint T), cs.map (fun c => (c.modulus,c.target)) = rs := by
  induction rs with
  | nil => exact ⟨[],rfl⟩
  | cons r rs ih =>
    obtain ⟨x,y,valid⟩ := roots r List.mem_cons_self
    obtain ⟨cs,hcs⟩ := ih (fun a ha => pos a (List.mem_cons_of_mem _ ha))
      (fun a ha => roots a (List.mem_cons_of_mem _ ha))
    have eq : (r.2:Int) - (T:Int) - (x^2+y^2) = (r.2:Int) - ((T:Int)+x^2+y^2) := by omega
    let c : NormConstraint T := ⟨r.1,r.2,x,y,pos r List.mem_cons_self,eq.symm ▸ valid⟩
    exact ⟨c::cs, by simp only [List.map_cons,hcs,c]⟩

/-- Simultaneous local realizability, together with the spacing budget,
places a global translated norm in the exponential interval. -/
theorem realize_targets {T E : Nat} (rs : List (Nat × Nat))
    (pos : ∀ r ∈ rs, 0 < r.1) (pair : (rs.map Prod.fst).Pairwise Nat.Coprime)
    (localRoots : ∀ r ∈ rs, ∃ x y : Int, (r.1:Int) ∣ (r.2:Int) - ((T:Int)+x^2+y^2))
    (budget : (rs.map Prod.fst).prod < 2^E) (large : 3 ≤ E) (offset : T ≤ 4^E) :
    ∃ x y : Nat, 2^E ≤ x ∧ x < 2^E+(rs.map Prod.fst).prod ∧ y < (rs.map Prod.fst).prod ∧
      4^E ≤ T+x^2+y^2 ∧ T+x^2+y^2 < 9^E ∧
      ∀ r ∈ rs, (T+x^2+y^2)%r.1 = r.2%r.1 := by
  obtain ⟨cs,rfl⟩ := chooseConstraints T rs pos localRoots
  simp only [List.map_map,Function.comp_def] at pair budget ⊢
  obtain ⟨x,y,hx,hxx,hy,lo,hi,hit⟩ := realize_below_nine cs pair budget large offset
  refine ⟨x,y,hx,hxx,hy,lo,hi,?_⟩
  intro r hr
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hr
  exact hit c hc

end SunBaseNine

#print axioms SunBaseNine.realize_below_nine
#print axioms SunBaseNine.prime_power_target_roots

#print axioms SunBaseNine.realize_targets
