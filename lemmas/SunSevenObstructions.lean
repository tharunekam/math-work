import SunSevenRays
import lemmas.SunInertCompanion

/-! Coupling the original, branch-verified companion-prime theorem with the
three selected residuals. Every prime in the resulting list has odd valuation. -/
namespace SunSevenObstructions
open SunRayInert SunSevenRays
open SunInertCompanion (Obstructs)

theorem not_clear_iff {r : Nat} : ¬ Clear r ↔ ∃ p, Obstructs p r := by
  constructor
  · intro bad
    apply Classical.byContradiction
    intro none
    apply bad
    intro p prime hp k u form
    exact Classical.byContradiction (fun absent => none ⟨p,prime,hp,k,u,form,absent⟩)
  · rintro ⟨p,prime,hp,k,u,form,absent⟩ good
    exact absent (good p prime hp k u form)

private theorem factor_of_obstruction {p r : Nat} (h : Obstructs p r) : InertFactor p r := by
  obtain ⟨prime,hp,k,u,form,_⟩ := h
  refine ⟨prime,hp,?_⟩
  rw [form,Nat.pow_succ]
  exact Nat.dvd_trans (Nat.dvd_mul_left p _) (Nat.dvd_mul_right ..)

private theorem reduced_product {p : Nat} (prime : PrimeByDivisors p) (ps : List Nat)
    (primes : ∀ q∈ps, PrimeByDivisors q) :
    ∃ u, ps.prod=p^(ps.count p)*u ∧ ¬p∣u := by
  induction ps with
  | nil =>
    exact ⟨1,by simp, fun h => by have le := Nat.le_of_dvd (by decide : 0<1) h; have := prime.1; omega⟩
  | cons q ps ih =>
    obtain ⟨u,eu,absent⟩ := ih (fun q h => primes q (List.mem_cons_of_mem _ h))
    by_cases eqn : q=p
    · subst q
      refine ⟨u,?_,absent⟩
      simp [Nat.pow_succ,eu,Nat.mul_comm,Nat.mul_left_comm]
    · have no : ¬p∣q := by
        intro div
        rcases (primes q (List.mem_cons_self ..)).2 p div with one|same
        · have := prime.1; omega
        · exact eqn same.symm
      have unit : p.Coprime q := by
        rcases prime.2 (p.gcd q) (Nat.gcd_dvd_left p q) with one|same
        · exact one
        · exact False.elim (no (same ▸ Nat.gcd_dvd_right p q))
      refine ⟨q*u,?_,fun h => absent (unit.dvd_of_dvd_mul_left h)⟩
      simp [eqn,eu,Nat.mul_left_comm]

/-- An explicit prime factor list with an odd multiplicity supplies exactly the
obstruction record expected by the original companion theorem. -/
theorem odd_count_obstructs {p r : Nat} (ps : List Nat) (prod : ps.prod=r)
    (primes : ∀ q∈ps, PrimeByDivisors q) (mem : p∈ps) (inert : p%4=3)
    (odd : ps.count p%2=1) : Obstructs p r := by
  have prime := primes p mem
  obtain ⟨u,eu,absent⟩ := reduced_product prime ps primes
  refine ⟨prime,inert,ps.count p/2,u,?_,absent⟩
  rw [← prod,show 2*(ps.count p/2)+1=ps.count p by omega]
  exact eu

/-- On a positive one-mod-four residual, an actual odd-multiplicity inert
prime in the factor list gives a different second odd-multiplicity inert prime. -/
theorem companion_from_list {p r : Nat} (ps : List Nat) (prod : ps.prod=r)
    (primes : ∀ q∈ps, PrimeByDivisors q) (mem : p∈ps) (inert : p%4=3)
    (odd : ps.count p%2=1) (modFour : r%4=1) :
    ∃ q, q≠p ∧ Obstructs p r ∧ Obstructs q r ∧ p*q∣r := by
  have hp := odd_count_obstructs ps prod primes mem inert odd
  obtain ⟨q,ne,hq,pair⟩ := SunInertCompanion.companion modFour hp
  exact ⟨q,ne,hp,hq,pair⟩

private theorem obstructed_pair {r : Nat} (h4 : r%4=1) (h : ¬ Clear r) :
    ∃ p q, p≠q ∧ Obstructs p r ∧ Obstructs q r := by
  obtain ⟨p,hp⟩ := not_clear_iff.mp h
  obtain ⟨q,ne,hq,_⟩ := SunInertCompanion.companion h4 hp
  exact ⟨p,q,Ne.symm ne,hp,hq⟩

private theorem collect {r s t : Nat} {xs ys zs : List Nat}
    (rs : Separated r s) (rt : Separated r t) (st : Separated s t)
    (a : xs.Nodup) (b : ys.Nodup) (c : zs.Nodup)
    (hx : ∀ p∈xs, Obstructs p r) (hy : ∀ p∈ys, Obstructs p s) (hz : ∀ p∈zs, Obstructs p t) :
    (xs++ys++zs).Nodup ∧ ∀ p∈xs++ys++zs, Obstructs p r ∨ Obstructs p s ∨ Obstructs p t := by
  constructor
  · apply List.pairwise_append.mpr
    refine ⟨List.pairwise_append.mpr ⟨a,b,?_⟩,c,?_⟩
    · rintro p hp q hq rfl
      exact rs p (factor_of_obstruction (hx p hp)) (factor_of_obstruction (hy p hq)).2.2
    · rintro p hp q hq rfl
      rcases List.mem_append.mp hp with h | h
      · exact rt p (factor_of_obstruction (hx p h)) (factor_of_obstruction (hz p hq)).2.2
      · exact st p (factor_of_obstruction (hy p h)) (factor_of_obstruction (hz p hq)).2.2
  · intro p h
    rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
      · exact Or.inl (hx p h)
      · exact Or.inr (Or.inl (hy p h))
    · exact Or.inr (Or.inr (hz p h))

/-- No condition on obstructions is assumed. At each prescribed seven-mod-eight
integer there is a small representation, a selected residual with all inert
valuations even, or six different primes of actual odd inert valuation. -/
theorem alternative {n : Nat} (hn : n%8=7) :
    Represented n ∨ ∃ b r s t, Triple n b r s t ∧
      (Clear r ∨ Clear s ∨ Clear t ∨
       ∃ xs : List Nat, xs.length=6 ∧ xs.Nodup ∧
         ∀ p∈xs, Obstructs p r ∨ Obstructs p s ∨ Obstructs p t) := by
  rcases all_inputs hn with smallInput | ⟨b,r,s,t,cert⟩
  · exact Or.inl smallInput
  · refine Or.inr ⟨b,r,s,t,cert,?_⟩
    by_cases hr : Clear r
    · exact Or.inl hr
    right
    by_cases hs : Clear s
    · exact Or.inl hs
    right
    by_cases ht : Clear t
    · exact Or.inl ht
    right
    obtain ⟨_,_,_,_,mr,ms,mt,_,_,_,rs,rt,st,_⟩ := cert
    obtain ⟨p,q,pq,pr,qr⟩ := obstructed_pair (by omega : r%4=1) hr
    obtain ⟨u,v,uv,us,vs⟩ := obstructed_pair (by omega : s%4=1) hs
    obtain ⟨w,z,wz,wt,zt⟩ := obstructed_pair (by omega : t%4=1) ht
    have pair (x y m : Nat) (hx : Obstructs x m) (hy : Obstructs y m) :
        ∀ p∈[x,y], Obstructs p m := by
      intro p hp
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl|rfl <;> assumption
    exact ⟨([p,q]++[u,v])++[w,z],rfl,collect rs rt st
      (by simpa) (by simpa) (by simpa) (pair p q r pr qr) (pair u v s us vs) (pair w z t wt zt)⟩

end SunSevenObstructions
