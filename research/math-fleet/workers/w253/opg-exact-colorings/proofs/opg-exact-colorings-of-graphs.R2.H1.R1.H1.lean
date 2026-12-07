import OMAReductions.R_opg_exact_colorings_of_graphs_R2_H1_R1

-- Credit: @tharunekam

/-!
Erickson's three boundary lines for the palette sizes of infinite complete graphs.

The parent reduction and the marked-bipartite necessary condition are due to
@i-qedaudit. @ordinarybob previously checked all finite pairs with c ≤ 512.
Stacey and Weidl and Ranđelović established asymptotic results for this problem.
The rainbow bipartition with marker colors follows Ranđelović's approach.
We implement the forced markers using the classical cyclic Latin squares of
odd order and use a short prime sieve to obtain effective bounds and complete
the remaining finite color palettes in Lean.
-/

namespace Erickson.Cutoffs

theorem quotient_cut {g p P z : Nat} (bound : 48*p^2 ≤ P) (hz : 0 < z)
    (split : g=P*z) : 4*p^2*(5*(2*z)+1) ≤ g := by
  have h1 := Nat.mul_le_mul_right z bound
  have h2 := Nat.mul_le_mul_left (p^2) (show 1 ≤ z by omega)
  have lhs : 4*p^2*(5*(2*z)+1) = 40*(p^2*z) + 4*p^2 := by
    rw [Nat.mul_add, Nat.mul_one]
    congr 1
    calc
      4 * p^2 * (5 * (2*z)) = (4*5*2)*(p^2*z) := by ac_rfl
      _ = _ := by rfl
  have rhs : 48 * p^2 * z = 48 * (p^2 * z) := Nat.mul_assoc _ _ _
  rw [Nat.mul_one] at h2
  omega

theorem four_product {p n a b c d : Nat} (small : 31 ≤ n) (above : p ≤ 32*n)
    (ha : n ≤ a) (hb : 2*n ≤ b) (hc : 4*n ≤ c) (hd : 8*n ≤ d) :
    48*p^2 ≤ a*b*c*d := by
  have square : 768 ≤ n*n := by
    have h := Nat.mul_le_mul small small
    omega
  have hfour := Nat.mul_le_mul_right (n*n) square
  have hps := Nat.pow_le_pow_left above 2
  have hprod := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc) hd
  calc
    48*p^2 ≤ 48*(32*n)^2 := Nat.mul_le_mul_left _ hps
    _ = 64*(768*(n*n)) := by
      rw [Nat.pow_two]
      calc
        _ = (48*32*32)*(n*n) := by ac_rfl
        _ = (64*768)*(n*n) := by rfl
        _ = _ := Nat.mul_assoc _ _ _
    _ ≤ 64*((n*n)*(n*n)) := Nat.mul_le_mul_left _ hfour
    _ = n*(2*n)*(4*n)*(8*n) := by
      calc
        _ = (2*4*8)*((n*n)*(n*n)) := by rfl
        _ = _ := by ac_rfl
    _ ≤ a*b*c*d := hprod

end Erickson.Cutoffs

namespace OMA.EricksonBoundary

/-- Four disjoint prime residue tests permit a five-point pigeonhole sieve. -/
def FourSmallPrimes (p a b c d : Nat) : Prop :=
  a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧ 5 ≤ a ∧ a < b ∧ b < c ∧ c < d ∧
  d < p ∧ 48*p^2 ≤ a*b*c*d

set_option maxRecDepth 8192 in
theorem four_small_primes {p : Nat} (hp : 29 ≤ p) :
    ∃ a b c d, FourSmallPrimes p a b c d := by
  by_cases first : p ≤ 44
  · refine ⟨13,17,19,23,?_,?_,?_,?_,by decide,by decide,by decide,by decide,by omega,?_⟩
    · decide
    · decide
    · decide
    · decide
    · have hs := Nat.pow_le_pow_left first 2
      omega
  by_cases second : p ≤ 205
  · refine ⟨31,37,41,43,?_,?_,?_,?_,by decide,by decide,by decide,by decide,by omega,?_⟩
    · decide
    · decide
    · decide
    · decide
    · have hs := Nat.pow_le_pow_left second 2
      omega
  by_cases third : p < 512
  · refine ⟨181,191,193,197,?_,?_,?_,?_,by decide,by decide,by decide,by decide,by omega,?_⟩
    · decide
    · decide
    · decide
    · decide
    · have hs := Nat.pow_le_pow_left (show p ≤ 511 by omega) 2
      omega
  let n := (p-1)/16
  have hn : 31 ≤ n := by dsimp [n]; omega
  have low : 16*n < p := by dsimp [n]; omega
  have high : p ≤ 32*n := by dsimp [n]; omega
  obtain ⟨a,ha,hal,hau⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
  obtain ⟨b,hb,hbl,hbu⟩ := Nat.exists_prime_lt_and_le_two_mul (2*n) (by omega)
  obtain ⟨c,hc,hcl,hcu⟩ := Nat.exists_prime_lt_and_le_two_mul (4*n) (by omega)
  obtain ⟨d,hd,hdl,hdu⟩ := Nat.exists_prime_lt_and_le_two_mul (8*n) (by omega)
  refine ⟨a,b,c,d,ha,hb,hc,hd,by omega,by omega,by omega,by omega,by omega,?_⟩
  exact Erickson.Cutoffs.four_product hn high hal.le hbl.le hcl.le hdl.le

end OMA.EricksonBoundary

namespace OMA.EricksonBoundary

def LeastMissing (g p : Nat) : Prop :=
  p.Prime ∧ p ≠ 2 ∧ ¬p ∣ g ∧ ∀ q < p, q.Prime → q ≠ 2 → q ∣ g

theorem exists_least_missing (g : Nat) (hg : 0 < g) : ∃ p, LeastMissing g p := by
  let q := (2*g+1).minFac
  have hp : q.Prime := Nat.minFac_prime (by omega : 2*g+1 ≠ 1)
  have hd : q ∣ 2*g+1 := Nat.minFac_dvd _
  have odd : q ≠ 2 := by
    intro he
    have h := hd
    rw [he] at h
    omega
  have miss : ¬q ∣ g := by
    intro h
    have hmul : q ∣ 2*g := dvd_mul_of_dvd_right h 2
    have hdif := Nat.dvd_sub hd hmul
    have : q ∣ 1 := by simpa only [Nat.add_sub_cancel_left] using hdif
    exact hp.not_dvd_one this
  have witnessed : ∃ p : Nat, p.Prime ∧ p ≠ 2 ∧ ¬p ∣ g := ⟨q,hp,odd,miss⟩
  obtain ⟨pp,p2,pg⟩ := Nat.find_spec witnessed
  refine ⟨Nat.find witnessed,pp,p2,pg,?_⟩
  intro a al ap a2
  by_contra no
  exact Nat.find_min witnessed al ⟨ap,a2,no⟩

theorem small_missing {g p : Nat} (h : LeastMissing g p) (limit : p < 29) :
    p=3 ∨ p=5 ∨ p=7 ∨ p=11 ∨ p=13 ∨ p=17 ∨ p=19 ∨ p=23 := by
  obtain ⟨pp,p2,_,_⟩ := h
  interval_cases p <;> norm_num at *

end OMA.EricksonBoundary

namespace OMA.EricksonBoundary

/-- Extract the common modulus by dividing g by four distinct prime factors.
All other prime factors of g survive this division. -/
theorem product_factor {g a b c d : Nat}
    (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime)
    (ab : a < b) (bc : b < c) (cd : c < d)
    (aG : a ∣ g) (bG : b ∣ g) (cG : c ∣ g) (dG : d ∣ g) :
    a*b*c*d ∣ g := by
  have a_b := (Nat.coprime_primes ha hb).mpr ab.ne
  have a_c := (Nat.coprime_primes ha hc).mpr (lt_trans ab bc).ne
  have a_d := (Nat.coprime_primes ha hd).mpr (lt_trans ab (lt_trans bc cd)).ne
  have b_c := (Nat.coprime_primes hb hc).mpr bc.ne
  have b_d := (Nat.coprime_primes hb hd).mpr (lt_trans bc cd).ne
  have c_d := (Nat.coprime_primes hc hd).mpr cd.ne
  have abG := a_b.mul_dvd_of_dvd_of_dvd aG bG
  have abcG := (Nat.coprime_mul_iff_left.mpr ⟨a_c,b_c⟩).mul_dvd_of_dvd_of_dvd abG cG
  exact (Nat.coprime_mul_iff_left.mpr
    ⟨Nat.coprime_mul_iff_left.mpr ⟨a_d,b_d⟩,c_d⟩).mul_dvd_of_dvd_of_dvd abcG dG

theorem prime_survives {g a b c d z q : Nat} (hq : q.Prime)
    (hg : g=(a*b*c*d)*z) (h : q ∣ g)
    (na : ¬q ∣ a) (nb : ¬q ∣ b) (nc : ¬q ∣ c) (nd : ¬q ∣ d) : q ∣ 2*z := by
  rw [hg] at h
  have hz : q ∣ z := by
    rcases hq.dvd_mul.mp h with prod | exact_z
    · rcases hq.dvd_mul.mp prod with abc | d_only
      · rcases hq.dvd_mul.mp abc with ab | c_only
        · exact (hq.dvd_mul.mp ab).elim (fun t => (na t).elim) (fun t => (nb t).elim)
        · exact (nc c_only).elim
      · exact (nd d_only).elim
    · exact exact_z
  exact dvd_mul_of_dvd_right hz 2

theorem quotient_cut {g p P z : Nat} (bound : 48*p^2 ≤ P) (hz : 0 < z)
    (split : g=P*z) : 4*p^2*(5*(2*z)+1) ≤ g := by
  have h1 := Nat.mul_le_mul_right z bound
  have h2 := Nat.mul_le_mul_left (p^2) (show 1 ≤ z by omega)
  nlinarith only [h1,h2,split,Nat.zero_le (p^2*z)]

end OMA.EricksonBoundary

namespace OMA.EricksonBoundary

/-- No collection of k singleton obstructions covers k+1 possible indices. -/
theorem avoid_candidates (k : Nat) (bad : Fin k → Fin (k+1) → Prop)
    (unique : ∀ q i j, bad q i → bad q j → i=j) :
    ∃ j, ∀ q, ¬bad q j := by
  classical
  by_contra not_found
  have assigned : ∀ j, ∃ q, bad q j := by
    intro j
    by_contra no
    exact not_found ⟨j,fun q h => no ⟨q,h⟩⟩
  let f : Fin (k+1) → Fin k := fun j => Classical.choose (assigned j)
  have blocked (j) : bad (f j) j := Classical.choose_spec (assigned j)
  have inj : Function.Injective f := by
    intro i j e
    exact unique (f j) i j (e ▸ blocked i) (blocked j)
  have count := Fintype.card_le_of_injective f inj
  simp only [Fintype.card_fin] at count
  omega

/-- Invert an affine map on the finite residue set, using the surjectivity of a coprime multiplier. -/
theorem initial_residue {p M : Nat} (pos : 0 < M) (cop : p.Coprime M) (r m : Nat) :
    ∃ h < M, Nat.ModEq M (r+p*h+2) m := by
  change ∃ h, h < M ∧ (r+p*h+2)%M = m%M
  have onto (t : Nat) : ∃ h, h < M ∧ (p*h)%M=t%M :=
    Nat.exists_mul_mod_eq_of_coprime t cop pos.ne'
  let t := (r+2)%M
  have small : t < M := Nat.mod_lt _ pos
  obtain ⟨h,lt,hm⟩ := onto (m+M-t)
  refine ⟨h,lt,?_⟩
  have order : r+p*h+2=(r+2)+(p*h) := by omega
  have finish : t+(m+M-t)=m+M := by omega
  rw [order, Nat.add_mod]
  change (t+(p*h)%M)%M=m%M
  rw [hm, Nat.add_mod_mod, finish, Nat.add_mod_right]

/-- Distinct indices below q give distinct residues modulo the auxiliary prime. -/
theorem bad_unique {q p M r m h n : Nat} (prime : q.Prime) (size : n ≤ q)
    (qp : ¬q∣p) (qM : ¬q∣M) (i j : Fin n)
    (hi : Nat.ModEq q (r+p*(h+M*i.val)+1) m)
    (hj : Nat.ModEq q (r+p*(h+M*j.val)+1) m) : i=j := by
  have both := hi.trans hj.symm
  have strip₁ := Nat.ModEq.add_left_cancel' r (Nat.ModEq.add_right_cancel' 1 both)
  have without_p := Nat.ModEq.cancel_left_of_coprime (prime.coprime_iff_not_dvd.mpr qp) strip₁
  have strip₂ := Nat.ModEq.add_left_cancel' h without_p
  have residue := Nat.ModEq.cancel_left_of_coprime (prime.coprime_iff_not_dvd.mpr qM) strip₂
  exact Fin.ext (residue.eq_of_lt_of_lt (lt_of_lt_of_le i.isLt size) (lt_of_lt_of_le j.isLt size))


/-- Pick a short arithmetic progression representative. Primes already
dividing M are controlled by the shared base congruence. -/
theorem sieve_candidates {p M k : Nat} (pos : 0 < M) (cop : p.Coprime M)
    (Q : Fin k → Nat) (prime : ∀ t, (Q t).Prime)
    (size : ∀ t, k+1 ≤ Q t) (fresh : ∀ t, ¬Q t ∣ p) (r m : Nat) :
    ∃ h < (k+1)*M, Nat.ModEq M (r+p*h+2) m ∧
      ∀ t, ¬Q t ∣ M → ¬Nat.ModEq (Q t) (r+p*h+1) m := by
  obtain ⟨h0,hlt,base⟩ := initial_residue pos cop r m
  let bad (t : Fin k) (j : Fin (k+1)) :=
    ¬Q t ∣ M ∧ Nat.ModEq (Q t) (r+p*(h0+M*j.val)+1) m
  have uniq : ∀ t i j, bad t i → bad t j → i=j := by
    intro t i j hi hj
    exact bad_unique (prime t) (size t) (fresh t) hi.1 i j hi.2 hj.2
  obtain ⟨j,ok⟩ := avoid_candidates k bad uniq
  refine ⟨h0+M*j.val,?_,?_,fun t hM h => ok t ⟨hM,h⟩⟩
  · have le := Nat.mul_le_mul_left M (show j.val ≤ k by omega)
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm k M]
    omega
  · have shift : Nat.ModEq M (h0+M*j.val) h0 := by
      rw [Nat.add_comm]
      exact Nat.ModEq.modulus_mul_add
    exact (((shift.mul_left p).add_left r).add_right 2).trans base


end OMA.EricksonBoundary

namespace OMA.EricksonBoundary

/-- A small prime that divides the common modulus cannot exclude a marker
when the common congruence has been shifted by two. -/
theorem common_safe {q M d m : Nat} (prime : q.Prime) (div : q ∣ M)
    (offset : Nat.ModEq M (d+2) m) : ¬Nat.ModEq q (d+1) m := by
  intro collision
  have eq12 : Nat.ModEq q 1 2 :=
    Nat.ModEq.add_left_cancel' d (collision.trans (Nat.ModEq.of_dvd div offset).symm)
  by_cases h2 : q=2
  · subst q
    norm_num [Nat.ModEq] at eq12
  · have qlarge : 2 < q := by have := prime.two_le; omega
    have one : 1 < q := by omega
    change 1%q=2%q at eq12
    rw [Nat.mod_eq_of_lt one,Nat.mod_eq_of_lt qlarge] at eq12
    omega

theorem forbidden_difference {q d m : Nat} (hlt : d < m) (dvd : q ∣ m-1-d) :
    Nat.ModEq q (d+1) m := by
  have eq : d+1+(m-1-d)=m := by omega
  have r := (Nat.modEq_zero_iff_dvd.mpr dvd).add_left (d+1)
  simpa only [eq,Nat.add_zero] using r.symm

/-- Once every prime below the side size and the side-size prime itself
have been excluded, a count of i selected small-side vertices cannot work. -/
theorem no_divisor {g p c d m : Nat} (missing : ¬p ∣ g)
    (cg : c=m+g) (dm : d < m) (colors : p ∣ c-1-d)
    (below : ∀ q < p, q.Prime → ¬Nat.ModEq q (d+1) m) :
    ∀ i, 2 ≤ i → i ≤ p → ¬i ∣ m-1-d := by
  intro i il iu hit
  let q := i.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega : i≠1)
  have qi : q ∣ i := Nat.minFac_dvd i
  have qp : q ≤ p := (Nat.le_of_dvd (by omega) qi).trans iu
  have qhit : q ∣ m-1-d := qi.trans hit
  by_cases eq : q=p
  · have phit : p ∣ m-1-d := eq ▸ qhit
    have hh := Nat.dvd_sub colors phit
    have dif : c-1-d-(m-1-d)=g := by omega
    exact missing (dif ▸ hh)
  · exact below q (lt_of_le_of_ne qp eq) hq (forbidden_difference dm qhit)

end OMA.EricksonBoundary

namespace OMA.EricksonBoundary

structure SieveParameters (p N : Nat) where
  M : Nat
  k : Nat
  Q : Fin k → Nat
  positive : 0 < M
  coprime : p.Coprime M
  budget : (k+1)*M ≤ N
  prime : ∀ i, (Q i).Prime
  size : ∀ i, k+1 ≤ Q i
  fresh : ∀ i, ¬Q i ∣ p
  covers : ∀ q : Fin p, q.val.Prime → q.val ∣ M ∨ ∃ i, Q i=q.val

theorem sifted_markers {p N : Nat} (cfg : SieveParameters p N) (r m : Nat) :
    ∃ h < N, ∀ q < p, q.Prime → ¬Nat.ModEq q (r+p*h+1) m := by
  obtain ⟨h,hlt,base,avoid⟩ :=
    sieve_candidates cfg.positive cfg.coprime cfg.Q cfg.prime cfg.size cfg.fresh r m
  refine ⟨h,lt_of_lt_of_le hlt cfg.budget,?_⟩
  intro q small prime
  by_cases divides : q ∣ cfg.M
  · exact common_safe prime divides base
  obtain ⟨j,eq⟩ := (cfg.covers ⟨q,small⟩ prime).resolve_left divides
  have hm : ¬cfg.Q j ∣ cfg.M := by simpa only [eq] using divides
  simpa only [eq] using avoid j hm

def configuration3 : SieveParameters 3 4 where
  M := 2
  k := 0
  Q := fun _ => 0
  positive := by decide
  coprime := by decide
  budget := by decide
  prime := by decide
  size := by decide
  fresh := by decide
  covers := by decide

def configuration5 : SieveParameters 5 12 where
  M := 6
  k := 0
  Q := fun _ => 0
  positive := by decide
  coprime := by decide
  budget := by decide
  prime := by decide
  size := by decide
  fresh := by decide
  covers := by decide

def configuration7 : SieveParameters 7 32 where
  M := 6
  k := 1
  Q := ![5]
  positive := by decide
  coprime := by decide
  budget := by decide
  prime := by decide
  size := by decide
  fresh := by decide
  covers := by decide

def configuration11 : SieveParameters 11 80 where
  M := 6
  k := 2
  Q := ![5, 7]
  positive := by decide
  coprime := by decide
  budget := by decide
  prime := by decide
  size := by decide
  fresh := by decide
  covers := by decide

def configuration13 : SieveParameters 13 192 where
  M := 6
  k := 3
  Q := ![5, 7, 11]
  positive := by decide
  coprime := by decide
  budget := by decide
  prime := by decide
  size := by decide
  fresh := by decide
  covers := by decide

def configuration17 : SieveParameters 17 448 where
  M := 6
  k := 4
  Q := ![5, 7, 11, 13]
  positive := by decide
  coprime := by decide
  budget := by decide
  prime := by decide
  size := by decide
  fresh := by decide
  covers := by decide

def configuration19 : SieveParameters 19 1024 where
  M := 30
  k := 4
  Q := ![7, 11, 13, 17]
  positive := by decide
  coprime := by decide
  budget := by decide
  prime := by decide
  size := by decide
  fresh := by decide
  covers := by decide

def configuration23 : SieveParameters 23 2304 where
  M := 210
  k := 4
  Q := ![11, 13, 17, 19]
  positive := by decide
  coprime := by decide
  budget := by decide
  prime := by decide
  size := by decide
  fresh := by decide
  covers := by decide

end OMA.EricksonBoundary

namespace OMA.EricksonBoundary

/-- Divide an arbitrary positive gap by four large prime factors and build
the common modulus for a sieve with exactly five candidates. -/
theorem large_configuration {g p : Nat} (positive : 0 < g)
    (least : LeastMissing g p) (large : 29 ≤ p) :
    ∃ (N : Nat) (_ : SieveParameters p N), 4*p^2*(N+1) ≤ g := by
  obtain ⟨prime,odd,miss,below⟩ := least
  obtain ⟨a,b,c,d,pa,pb,pc,pd,a5,ab,bc,cd,dp,product⟩ := four_small_primes large
  have aG := below a (by omega) pa (by omega)
  have bG := below b (by omega) pb (by omega)
  have cG := below c (by omega) pc (by omega)
  have dG := below d dp pd (by omega)
  obtain ⟨z,split⟩ := product_factor pa pb pc pd ab bc cd aG bG cG dG
  have zpos : 0 < z := by
    by_contra! hz
    have eq : z=0 := by omega
    simp only [eq,Nat.mul_zero] at split
    omega
  have zG : z ∣ g := by rw [split]; exact dvd_mul_left _ _
  have cop : p.Coprime (2*z) := by
    apply prime.coprime_iff_not_dvd.mpr
    intro bad
    rcases prime.dvd_mul.mp bad with two | hz
    · have := Nat.le_of_dvd (by decide : 0 < 2) two
      omega
    · exact miss (hz.trans zG)
  let Q : Fin 4 → Nat := ![a,b,c,d]
  have Qprime : ∀ i, (Q i).Prime := by
    intro i
    fin_cases i <;> simp [Q] <;> assumption
  have Qsize : ∀ i, 5 ≤ Q i := by
    intro i
    fin_cases i <;> simp [Q] <;> omega
  have Qbelow : ∀ i, Q i < p := by
    intro i
    fin_cases i <;> simp [Q] <;> omega
  have Qfresh : ∀ i, ¬Q i ∣ p := by
    intro i h
    have eq := (Nat.prime_dvd_prime_iff_eq (Qprime i) prime).mp h
    exact (Qbelow i).ne eq
  let cfg : SieveParameters p (5*(2*z)) := {
    M := 2*z
    k := 4
    Q := Q
    positive := by omega
    coprime := cop
    budget := le_rfl
    prime := Qprime
    size := Qsize
    fresh := Qfresh
    covers := by
      intro q hq
      by_cases h2 : q.val=2
      · left
        rw [h2]
        exact dvd_mul_right _ _
      have qG := below q.val q.isLt hq h2
      by_cases qa : q.val=a
      · exact Or.inr ⟨0, by simpa [Q] using qa.symm⟩
      by_cases qb : q.val=b
      · exact Or.inr ⟨1, by simpa [Q] using qb.symm⟩
      by_cases qc : q.val=c
      · exact Or.inr ⟨2, by simpa [Q] using qc.symm⟩
      by_cases qd : q.val=d
      · exact Or.inr ⟨3, by simpa [Q] using qd.symm⟩
      exact Or.inl (prime_survives hq split qG
        (fun h => qa ((Nat.prime_dvd_prime_iff_eq hq pa).mp h))
        (fun h => qb ((Nat.prime_dvd_prime_iff_eq hq pb).mp h))
        (fun h => qc ((Nat.prime_dvd_prime_iff_eq hq pc).mp h))
        (fun h => qd ((Nat.prime_dvd_prime_iff_eq hq pd).mp h))) }
  exact ⟨_,cfg,quotient_cut product zpos split⟩

end OMA.EricksonBoundary

namespace OMA.EricksonBoundary

/-- The primorial cutoff forces enough large-side vertices to carry the
triangle markers, and forces every potential forbidden palette to see every
marker. The assumptions are the integer equations of the construction. -/
theorem triangle_sizes {c m g p N d b L e : Nat}
    (hp : 3 ≤ p) (large : 4*p^2*(N+1) ≤ g) (hd : d < p*N)
    (g_to_c : 2*g ≤ c) (c_to_m : c ≤ 2*m) (g_to_m : g ≤ m)
    (palette : c = p*b+d+1) (division : b = 3*L+e) (extra : e ≤ 5) :
    d ≤ L ∧ b+d+1 < m ∧ p*(L+e)+d+1 < m := by
  have ppos : 0 < p := by omega
  have large' : 4*(p*(p*N))+4*(p*p) ≤ g := by
    calc
      _ = 4*p^2*(N+1) := by
        rw [Nat.mul_add, Nat.mul_one, Nat.pow_two]
        congr 1
        ac_rfl
      _ ≤ g := large
  have hN := Nat.mul_le_mul_right (p*N) hp
  have hp3 := Nat.mul_le_mul_right p hp
  have pd := Nat.mul_lt_mul_of_pos_left hd ppos
  have room : 2*d+2+10*p < m := by omega
  have bd : 3*d+3 ≤ b := by
    apply Nat.le_of_not_lt
    intro hb
    have hle := Nat.mul_le_mul_left p (show b ≤ 3*d+2 by omega)
    have er : p*(3*d+2) = 3*(p*d)+2*p := by
      rw [Nat.mul_add]
      congr 1 <;> ac_rfl
    omega
  have b3 := Nat.mul_le_mul_right b hp
  have pe := Nat.mul_le_mul_left p extra
  have per : p*5=5*p := Nat.mul_comm _ _
  have total : 3*(p*(L+e)) = p*b+2*(p*e) := by
    rw [division,Nat.mul_add,Nat.mul_add,Nat.mul_add]
    have re : 3*(p*L) = p*(3*L) := by ac_rfl
    omega
  omega


/-- Recover the triangle division directly from the quotient and the chosen
sieve index. This statement contains all natural-number input expected by the
finite graph transfer apart from the independent divisor exclusions. -/
theorem realize_sieved_marker {c m g p N h : Nat} (hp : 3 ≤ p)
    (large : 4*p^2*(N+1) ≤ g) (g_to_c : 2*g ≤ c)
    (c_to_m : c ≤ 2*m) (g_to_m : g ≤ m) (hN : h < N) :
    let d := (c-1)%p + p*h
    ∃ b L e : Nat, 0 < L ∧ L%2=1 ∧ e ≤ 5 ∧ d ≤ L ∧ d < m ∧ p∣c-1-d ∧
      b=3*L+e ∧ c=p*b+d+1 ∧ b+d+1 < m ∧ p*(L+e)+d+1 < m := by
  let r := (c-1)%p
  let d := r+p*h
  change ∃ b L e : Nat, 0 < L ∧ L%2=1 ∧ e ≤ 5 ∧ d ≤ L ∧ d < m ∧ p∣c-1-d ∧
    b=3*L+e ∧ c=p*b+d+1 ∧ b+d+1 < m ∧ p*(L+e)+d+1 < m
  have pos : 0 < p := by omega
  have rlt : r < p := Nat.mod_lt _ pos
  have step := Nat.mul_le_mul_left p (show h+1 ≤ N by omega)
  rw [Nat.mul_add, Nat.mul_one] at step
  have dN : d < p*N := by dsimp [d]; omega
  have pN := Nat.mul_le_mul_right (p*N) hp
  have pp := Nat.mul_le_mul_right p hp
  have room : 4*(p*(p*N))+4*(p*p) ≤ g := by
    calc
      _ = 4*p^2*(N+1) := by
        rw [Nat.mul_add, Nat.mul_one, Nat.pow_two]
        congr 1
        ac_rfl
      _ ≤ g := large
  have dm : d < m := by omega
  let a := (c-1)/p
  have base : r+p*a=c-1 := Nat.mod_add_div _ _
  have le : h ≤ a := by
    apply Nat.le_of_not_lt
    intro bad
    have lt := Nat.mul_lt_mul_of_pos_left bad pos
    have dc : r+p*h < c := by dsimp [d] at dN; omega
    omega
  let b := a-h
  have decomp : a=h+b := by dsimp [b]; omega
  rw [decomp,Nat.mul_add] at base
  have palette : c=p*b+d+1 := by dsimp [d]; omega
  have b3 : 3 ≤ b := by
    apply Nat.le_of_not_lt
    intro bad
    have sm := Nat.mul_le_mul_left p (show b ≤ 2 by omega)
    rw [Nat.mul_comm p 2] at sm
    omega
  let L := 2*((b/3-1)/2)+1
  let e := b-3*L
  have odd : L%2=1 := by dsimp [L]; omega
  have divn : b=3*L+e := by dsimp [e,L]; omega
  have extra : e ≤ 5 := by dsimp [e,L]; omega
  obtain ⟨markers,fewL,fewR⟩ := triangle_sizes hp large dN g_to_c c_to_m g_to_m palette divn extra
  exact ⟨b,L,e,by dsimp [L]; omega,odd,extra,markers,dm,⟨b,by omega⟩,divn,palette,fewL,fewR⟩


end OMA.EricksonBoundary

/-! Finite triangle witnesses for Erickson's boundary cases. The enumeration
uses q times every integer g/q below the rigorous cut, and all u=0,1,2.
Each nonzero entry encodes a+128*d. The 70 residual pairs are handled by
the separate signed-parent or homogeneous-class certificates. -/

namespace OMA.EricksonBoundary

def finiteExceptions : List (Nat × Nat) := [
  (11, 6), (12, 7), (15, 8), (16, 9), (18, 10), (20, 10),
  (21, 11), (22, 11), (23, 12), (24, 13), (27, 14), (28, 15),
  (32, 16), (33, 17), (35, 18), (36, 19), (42, 22), (44, 22),
  (45, 23), (46, 23), (47, 24), (48, 25), (12, 6), (13, 7),
  (14, 8), (18, 9), (19, 10), (20, 11), (24, 12), (25, 13),
  (26, 14), (36, 18), (37, 19), (38, 20), (48, 24), (49, 25),
  (50, 26), (55, 28), (56, 29), (72, 36), (73, 37), (74, 38),
  (84, 42), (85, 43), (108, 54), (109, 55), (110, 56), (168, 84),
  (169, 85), (170, 86), (230, 116), (30, 15), (31, 16), (32, 17),
  (60, 30), (61, 31), (62, 32), (180, 90), (181, 91), (182, 92),
  (240, 120), (241, 121), (242, 122), (360, 180), (361, 181), (420, 210),
  (421, 211), (422, 212), (840, 420), (841, 421)]

def factorial : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * factorial n

def triangleParams (c m a d : Nat) : Prop :=
  let b := (c-1-d)/a
  let L := 2*((b/3-1)/2)+1
  let e := b-3*L
  2 ≤ a ∧ 0 < L ∧ L % 2 = 1 ∧ d ≤ L ∧ e ≤ 5 ∧ b = 3*L+e ∧
    c = a*b+d+1 ∧ b+d+1 < m ∧ a*(L+e)+d+1 < m ∧
    (m-1-d).gcd (factorial a) = 1

instance (c m a d : Nat) : Decidable (triangleParams c m a d) := by
  unfold triangleParams
  infer_instance

def finiteRow (p gapMultiple index code : Nat) : Bool :=
  let g := gapMultiple * (index / 3)
  let u := index % 3
  let c := 2*g+u
  let m := g+u
  decide (g % p = 0) || decide (c ≤ 10) || decide (m < 3) ||
    (decide (0 < code) && decide (triangleParams c m (code%128) (code/128))) ||
    finiteExceptions.contains (c,m)

def codes3 : Array Nat := #[
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 132, 0,
  0, 5, 133, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 136, 0, 0, 3, 131, 259, 0,
  0, 0, 0, 0, 3, 387, 0, 0, 0, 0, 0, 132, 260, 388, 13, 141, 0, 0, 0, 0, 0, 0, 3,
  0, 0, 0, 0, 0, 0, 131, 259, 387, 3, 131, 259, 0, 0, 0, 515, 643, 3, 387, 515, 643, 0, 0,
  0, 132, 260, 388, 3, 131, 259, 0, 0, 0, 515, 643, 3, 387, 515, 643, 0, 0, 0, 131, 259, 387, 3,
  131, 259, 0, 0, 0, 515, 643, 3, 387, 515, 643, 0, 0, 0, 131, 259, 387, 3, 131, 259, 0, 0, 0,
  515, 643, 3, 387, 515, 643, 0, 0, 0, 131, 259, 387, 3, 131, 259, 0, 0, 0, 515, 643, 3, 387, 515,
  643, 0, 0, 0, 131, 259, 387, 3, 131, 259, 0, 0, 0, 515, 643, 3, 387, 515, 643, 0, 0, 0, 131,
  259, 387, 3, 131, 259, 0, 0, 0, 515, 643, 3, 387, 515, 643, 0, 0, 0, 131, 259, 387, 3, 131, 259,
  0, 0, 0, 515, 643, 3, 387, 515, 643, 0, 0, 0, 131, 259, 387, 3, 131, 259, 0, 0, 0, 515, 643,
  3, 387, 515, 643, 0, 0, 0, 131, 259, 387, 3, 131, 259, 0, 0, 0, 515, 643, 3, 387, 515, 643, 0,
  0, 0, 131, 259, 387, 3, 131, 259, 0, 0, 0, 515, 643, 3, 387, 515, 643, 0, 0, 0, 131, 259, 387,
  3, 131, 259, 0, 0, 0, 515, 643, 3, 387, 515, 643, 0, 0, 0, 131, 259, 387, 3, 131, 259, 0, 0,
  0, 515, 643, 3, 387, 515, 643, 0, 0, 0, 131, 259, 387, 3, 131, 259, 0, 0, 0, 515, 643, 3, 387,
  515, 643, 0, 0, 0, 131, 259, 387, 3, 131, 259, 0, 0, 0, 515, 643, 3, 387, 515, 643, 0, 0, 0,
  131, 259, 387, 3, 131, 259, 0, 0, 0, 515, 643, 3, 387, 515, 643, 0, 0, 0, 131, 259, 387, 3, 131,
  259, 0, 0, 0, 515, 643, 3, 387, 515, 643, 0, 0, 0, 131, 259, 387, 3, 131, 259, 0, 0, 0, 515,
  643, 3, 387, 515, 643, 0, 0, 0, 131, 259, 387, 3, 131, 259, 0, 0, 0, 515, 643, 3, 387, 515, 643,
  0, 0, 0, 131, 259, 387, 3, 131, 259, 0, 0, 0, 515, 643, 3, 387, 515, 643, 0, 0, 0, 131, 259,
  387, 3, 131, 259, 0, 0, 0, 515, 643, 3, 387, 515, 643, 0, 0, 0, 131, 259, 387, 3, 131, 259, 0,
  0, 0, 515, 643, 3, 387, 515, 643, 0, 0, 0, 131, 259, 387, 3, 131, 259, 0, 0, 0, 515, 643, 3,
  387, 515, 643, 0, 0, 0, 131, 259, 387, 3, 131, 259, 0, 0, 0, 515, 643, 3, 387, 515, 643, 0, 0,
  0, 131, 259, 387, 3, 131, 259, 0, 0, 0, 515, 643, 3, 387, 515, 643, 0, 0, 0, 131, 259, 387, 3,
  131, 259, 0, 0, 0, 515, 643, 3, 387, 515, 643]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem small_prime_3 : ∀ i : Fin 540,
    finiteRow 3 1 i.val (codes3[i.val]!) = true := by decide +kernel


def codes5 : Array Nat := #[
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 132, 260,
  388, 0, 0, 0, 389, 0, 0, 0, 0, 0, 132, 260, 388, 0, 0, 0, 132, 260, 388, 0, 0, 5, 0,
  0, 0, 5, 133, 261, 132, 260, 388, 0, 0, 0, 389, 517, 645, 0, 0, 0, 132, 260, 388, 773, 901, 7,
  901, 260, 388, 13, 141, 5, 0, 0, 0, 5, 133, 261, 133, 261, 389, 0, 0, 0, 389, 517, 645, 0, 0,
  0, 132, 260, 388, 773, 901, 1029, 901, 1029, 1157, 7, 135, 5, 0, 0, 0, 5, 133, 261, 133, 261, 389, 1541,
  1669, 0, 389, 517, 645, 0, 0, 0, 1925, 260, 388, 773, 901, 1029, 901, 1029, 1157, 519, 647, 5, 0, 0, 0,
  5, 133, 261, 133, 261, 389, 1541, 1669, 1797, 389, 517, 645, 0, 0, 0, 1925, 2053, 2181, 773, 901, 1029, 901, 1029,
  1157, 2309, 2437, 5, 0, 0, 0, 5, 133, 261, 133, 261, 389, 1541, 1669, 1797, 389, 517, 645, 0, 0, 0, 1925,
  2053, 2181, 773, 901, 1029, 901, 1029, 1157, 2309, 2437, 5, 0, 0, 0, 5, 133, 261, 133, 261, 389, 1541, 1669, 1797,
  389, 517, 645, 0, 0, 0, 1925, 2053, 2181, 773, 901, 1029, 901, 1029, 1157, 2309, 2437, 5, 0, 0, 0, 5, 133,
  261, 133, 261, 389, 1541, 1669, 1797, 389, 517, 645, 0, 0, 0, 1925, 2053, 2181, 773, 901, 1029, 901, 1029, 1157, 2309,
  2437, 5, 0, 0, 0, 5, 133, 261, 133, 261, 389, 1541, 1669, 1797, 389, 517, 645, 0, 0, 0, 1925, 2053, 2181,
  773, 901, 1029, 901, 1029, 1157, 2309, 2437, 5, 0, 0, 0, 5, 133, 261, 133, 261, 389, 1541, 1669, 1797, 389, 517,
  645, 0, 0, 0, 1925, 2053, 2181, 773, 901, 1029, 901, 1029, 1157, 2309, 2437, 5, 0, 0, 0, 5, 133, 261, 133,
  261, 389, 1541, 1669, 1797, 389, 517, 645, 0, 0, 0, 1925, 2053, 2181, 773, 901, 1029, 901, 1029, 1157, 2309, 2437, 5,
  0, 0, 0, 5, 133, 261, 133, 261, 389, 1541, 1669, 1797, 389, 517, 645, 0, 0, 0, 1925, 2053, 2181, 773, 901,
  1029, 901, 1029, 1157, 2309, 2437, 5, 0, 0, 0, 5, 133, 261, 133, 261, 389, 1541, 1669, 1797, 389, 517, 645, 0,
  0, 0, 1925, 2053, 2181, 773, 901, 1029, 901, 1029, 1157, 2309, 2437, 5, 0, 0, 0, 5, 133, 261, 133, 261, 389,
  1541, 1669, 1797, 389, 517, 645, 0, 0, 0, 1925, 2053, 2181, 773, 901, 1029, 901, 1029, 1157, 2309, 2437, 5, 0, 0,
  0, 5, 133, 261, 133, 261, 389, 1541, 1669, 1797, 389, 517, 645, 0, 0, 0, 1925, 2053, 2181, 773, 901, 1029, 901,
  1029, 1157, 2309, 2437, 5, 0, 0, 0, 5, 133, 261, 133, 261, 389, 1541, 1669, 1797, 389, 517, 645, 0, 0, 0,
  1925, 2053, 2181, 773, 901, 1029, 901, 1029, 1157, 2309, 2437, 5, 0, 0, 0, 5, 133, 261, 133, 261, 389, 1541, 1669,
  1797, 389, 517, 645, 0, 0, 0, 1925, 2053, 2181, 773, 901, 1029, 901, 1029, 1157, 2309, 2437, 5, 0, 0, 0, 5,
  133, 261, 133, 261, 389, 1541, 1669, 1797, 389, 517, 645, 0, 0, 0, 1925, 2053, 2181, 773, 901, 1029, 901, 1029, 1157,
  2309, 2437, 5, 0, 0, 0, 5, 133, 261, 133, 261, 389, 1541, 1669, 1797, 389, 517, 645, 0, 0, 0, 1925, 2053,
  2181, 773, 901, 1029, 901, 1029, 1157, 2309, 2437, 5, 0, 0, 0, 5, 133, 261, 133, 261, 389, 1541, 1669, 1797, 389,
  517, 645, 0, 0, 0, 1925, 2053, 2181, 773, 901, 1029, 901, 1029, 1157, 2309, 2437, 5, 0, 0, 0, 5, 133, 261,
  133, 261, 389, 1541, 1669, 1797, 389, 517, 645, 0, 0, 0, 1925, 2053, 2181, 773, 901, 1029, 901, 1029, 1157, 2309, 2437,
  5, 0, 0, 0, 5, 133, 261, 133, 261, 389, 1541, 1669, 1797, 389, 517, 645, 0, 0, 0, 1925, 2053, 2181, 773,
  901, 1029, 901, 1029, 1157, 2309, 2437, 5, 0, 0, 0, 5, 133, 261, 133, 261, 389, 1541, 1669, 1797, 389, 517, 645,
  0, 0, 0, 1925, 2053, 2181, 773, 901, 1029, 901, 1029, 1157, 2309, 2437, 5, 0, 0, 0, 5, 133, 261, 133, 261,
  389, 1541, 1669, 1797, 389, 517, 645, 0, 0, 0, 1925, 2053, 2181, 773, 901, 1029, 901, 1029, 1157, 2309, 2437, 5, 0,
  0, 0, 5, 133, 261, 133, 261, 389, 1541, 1669, 1797, 389, 517, 645, 0, 0, 0, 1925, 2053, 2181, 773, 901, 1029,
  901, 1029, 1157, 2309, 2437, 5, 0, 0, 0, 5, 133, 261, 133, 261, 389, 1541, 1669, 1797, 389, 517, 645, 0, 0,
  0, 1925, 2053, 2181, 773, 901, 1029, 901, 1029, 1157, 2309, 2437, 5, 0, 0, 0, 5, 133, 261, 133, 261, 389, 1541,
  1669, 1797, 389, 517, 645, 0, 0, 0, 1925, 2053, 2181, 773, 901, 1029, 901, 1029, 1157, 2309, 2437, 5, 0, 0, 0,
  5, 133, 261, 133, 261, 389, 1541, 1669, 1797, 389, 517, 645, 0, 0, 0, 1925, 2053, 2181, 773, 901, 1029, 901, 1029,
  1157, 2309, 2437, 5, 0, 0, 0, 5, 133, 261, 133, 261, 389, 1541, 1669, 1797, 389, 517, 645, 0, 0, 0, 1925,
  2053, 2181, 773, 901, 1029, 901, 1029, 1157, 2309, 2437, 5, 0, 0, 0, 5, 133, 261, 133, 261, 389, 1541, 1669, 1797,
  389, 517, 645, 0, 0, 0, 1925, 2053, 2181, 773, 901, 1029, 901, 1029, 1157, 2309, 2437, 5, 0, 0, 0, 5, 133,
  261, 133, 261, 389, 1541, 1669, 1797, 389, 517, 645, 0, 0, 0, 1925, 2053, 2181, 773, 901, 1029, 901, 1029, 1157, 2309,
  2437, 5, 0, 0, 0, 5, 133, 261, 133, 261, 389, 1541, 1669, 1797, 389, 517, 645, 0, 0, 0, 1925, 2053, 2181,
  773, 901, 1029, 901, 1029, 1157, 2309, 2437, 5, 0, 0, 0, 5, 133, 261, 133, 261, 389, 1541, 1669, 1797, 389, 517,
  645, 0, 0, 0, 1925, 2053, 2181, 773, 901, 1029, 901, 1029, 1157, 2309, 2437, 5, 0, 0, 0, 5, 133, 261, 133,
  261, 389, 1541, 1669, 1797, 389, 517, 645, 0, 0, 0, 1925, 2053, 2181, 773, 901, 1029, 901, 1029, 1157, 2309, 2437, 5,
  0, 0, 0, 5, 133, 261, 133, 261, 389, 1541, 1669, 1797, 389, 517, 645, 0, 0, 0, 1925, 2053, 2181, 773, 901,
  1029, 901, 1029, 1157, 2309, 2437, 5, 0, 0, 0, 5, 133, 261, 133, 261, 389, 1541, 1669, 1797, 389, 517, 645, 0,
  0, 0, 1925, 2053, 2181, 773, 901, 1029, 901, 1029, 1157, 2309, 2437, 5, 0, 0, 0, 5, 133, 261, 133, 261, 389,
  1541, 1669, 1797, 389, 517, 645, 0, 0, 0, 1925, 2053, 2181, 773, 901, 1029, 901, 1029, 1157, 2309, 2437, 5, 0, 0,
  0, 5, 133, 261, 133, 261, 389, 1541, 1669, 1797, 389, 517, 645, 0, 0, 0, 1925, 2053, 2181, 773, 901, 1029, 901,
  1029, 1157, 2309, 2437, 5, 0, 0, 0, 5, 133, 261, 133, 261, 389, 1541, 1669, 1797, 389, 517, 645, 0, 0, 0,
  1925, 2053, 2181, 773, 901, 1029, 901, 1029, 1157, 2309, 2437, 5, 0, 0, 0, 5, 133, 261, 133, 261, 389, 1541, 1669,
  1797, 389, 517, 645, 0, 0, 0, 1925, 2053, 2181, 773, 901, 1029, 901, 1029, 1157, 2309, 2437, 5, 0, 0, 0, 5,
  133, 261, 133, 261, 389, 1541, 1669, 1797, 389, 517, 645, 0, 0, 0, 1925, 2053, 2181, 773, 901, 1029, 901, 1029, 1157,
  2309, 2437, 5, 0, 0, 0, 5, 133, 261, 133, 261, 389, 1541, 1669, 1797, 389, 517, 645, 0, 0, 0, 1925, 2053,
  2181, 773, 901, 1029, 901, 1029, 1157, 2309, 2437, 5, 0, 0, 0, 5, 133, 261, 133, 261, 389, 1541, 1669, 1797, 389,
  517, 645, 0, 0, 0, 1925, 2053, 2181, 773, 901, 1029, 901, 1029, 1157]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem small_prime_5 : ∀ i : Fin 1302,
    finiteRow 5 3 i.val (codes5[i.val]!) = true := by decide +kernel


def codes7 : Array Nat := #[
  0, 0, 0, 0, 0, 0, 0, 0, 0, 132, 260, 388, 7, 135, 263, 132, 260, 388, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 391, 519, 647, 1543, 1671, 7, 903, 1031, 1159, 0, 0, 19, 132, 260, 388, 0, 0, 0, 135,
  263, 391, 1287, 1415, 1543, 132, 260, 388, 7, 135, 263, 132, 260, 388, 2311, 2439, 2567, 0, 0, 0, 2823, 2951, 3079,
  391, 519, 647, 1543, 1671, 7, 903, 1031, 1159, 2055, 2183, 2311, 3207, 3335, 3463, 0, 0, 0, 135, 263, 391, 1287, 1415,
  1543, 4231, 4359, 4487, 7, 135, 263, 4743, 4871, 4999, 2311, 2439, 2567, 0, 0, 0, 2823, 2951, 3079, 391, 519, 647, 1543,
  1671, 7, 903, 1031, 1159, 2055, 2183, 2311, 3207, 3335, 3463, 0, 0, 0, 135, 263, 391, 1287, 1415, 1543, 4231, 4359, 4487,
  7, 135, 263, 4743, 4871, 4999, 2311, 2439, 2567, 0, 0, 0, 2823, 2951, 3079, 391, 519, 647, 1543, 1671, 7, 903, 1031,
  1159, 2055, 2183, 2311, 3207, 3335, 3463, 0, 0, 0, 135, 263, 391, 1287, 1415, 1543, 4231, 4359, 4487, 7, 135, 263, 4743,
  4871, 4999, 2311, 2439, 2567, 0, 0, 0, 2823, 2951, 3079, 391, 519, 647, 1543, 1671, 7, 903, 1031, 1159, 2055, 2183, 2311,
  3207, 3335, 3463, 0, 0, 0, 135, 263, 391, 1287, 1415, 1543, 4231, 4359, 4487, 7, 135, 263, 4743, 4871, 4999, 2311, 2439,
  2567, 0, 0, 0, 2823, 2951, 3079, 391, 519, 647, 1543, 1671, 7, 903, 1031, 1159, 2055, 2183, 2311, 3207, 3335, 3463, 0,
  0, 0, 135, 263, 391, 1287, 1415, 1543, 4231, 4359, 4487, 7, 135, 263, 4743, 4871, 4999, 2311, 2439, 2567, 0, 0, 0,
  2823, 2951, 3079, 391, 519, 647, 1543, 1671, 7, 903, 1031, 1159, 2055, 2183, 2311, 3207, 3335, 3463, 0, 0, 0, 135, 263,
  391, 1287, 1415, 1543, 4231, 4359, 4487, 7, 135, 263, 4743, 4871, 4999, 2311, 2439, 2567, 0, 0, 0, 2823, 2951, 3079, 391,
  519, 647, 1543, 1671, 7, 903, 1031, 1159, 2055, 2183, 2311, 3207, 3335, 3463, 0, 0, 0, 135, 263, 391, 1287, 1415, 1543,
  4231, 4359, 4487, 7, 135, 263, 4743, 4871, 4999, 2311, 2439, 2567, 0, 0, 0, 2823, 2951, 3079, 391, 519, 647, 1543, 1671,
  7, 903, 1031, 1159, 2055, 2183, 2311, 3207, 3335, 3463, 0, 0, 0, 135, 263, 391, 1287, 1415, 1543, 4231, 4359, 4487, 7,
  135, 263, 4743, 4871, 4999, 2311, 2439, 2567, 0, 0, 0, 2823, 2951, 3079, 391, 519, 647, 1543, 1671, 7, 903, 1031, 1159,
  2055, 2183, 2311, 3207, 3335, 3463, 0, 0, 0, 135, 263, 391, 1287, 1415, 1543, 4231, 4359, 4487, 7, 135, 263, 4743, 4871,
  4999, 2311, 2439, 2567, 0, 0, 0, 2823, 2951, 3079, 391, 519, 647, 1543, 1671, 7, 903, 1031, 1159, 2055, 2183, 2311, 3207,
  3335, 3463, 0, 0, 0, 135, 263, 391, 1287, 1415, 1543, 4231, 4359, 4487, 7, 135, 263, 4743, 4871, 4999, 2311, 2439, 2567,
  0, 0, 0, 2823, 2951, 3079, 391, 519, 647, 1543, 1671, 7, 903, 1031, 1159, 2055, 2183, 2311, 3207, 3335, 3463, 0, 0,
  0, 135, 263, 391, 1287, 1415, 1543, 4231, 4359, 4487, 7, 135, 263, 4743, 4871, 4999, 2311, 2439, 2567, 0, 0, 0, 2823,
  2951, 3079, 391, 519, 647, 1543, 1671, 7, 903, 1031, 1159, 2055, 2183, 2311, 3207, 3335, 3463, 0, 0, 0, 135, 263, 391,
  1287, 1415, 1543, 4231, 4359, 4487, 7, 135, 263, 4743, 4871, 4999, 2311, 2439, 2567, 0, 0, 0, 2823, 2951, 3079, 391, 519,
  647, 1543, 1671, 7, 903, 1031, 1159, 2055, 2183, 2311, 3207, 3335, 3463, 0, 0, 0, 135, 263, 391, 1287, 1415, 1543, 4231,
  4359, 4487, 7, 135, 263, 4743, 4871, 4999, 2311, 2439, 2567, 0, 0, 0, 2823, 2951, 3079, 391, 519, 647, 1543, 1671, 7,
  903, 1031, 1159, 2055, 2183, 2311, 3207, 3335, 3463, 0, 0, 0, 135, 263, 391, 1287, 1415, 1543, 4231, 4359, 4487, 7, 135,
  263, 4743, 4871, 4999, 2311, 2439, 2567, 0, 0, 0, 2823, 2951, 3079, 391, 519, 647, 1543, 1671, 7, 903, 1031, 1159, 2055,
  2183, 2311, 3207, 3335, 3463, 0, 0, 0, 135, 263, 391, 1287, 1415, 1543, 4231, 4359, 4487, 7, 135, 263, 4743, 4871, 4999,
  2311, 2439, 2567, 0, 0, 0, 2823, 2951, 3079, 391, 519, 647, 1543, 1671, 7, 903, 1031, 1159, 2055, 2183, 2311, 3207, 3335,
  3463, 0, 0, 0, 135, 263, 391, 1287, 1415, 1543, 4231, 4359, 4487, 7, 135, 263, 4743, 4871, 4999, 2311, 2439, 2567, 0,
  0, 0, 2823, 2951, 3079, 391, 519, 647, 1543, 1671, 7, 903, 1031, 1159, 2055, 2183, 2311, 3207, 3335, 3463, 0, 0, 0,
  135, 263, 391, 1287, 1415, 1543, 4231, 4359, 4487, 7, 135, 263, 4743, 4871, 4999, 2311, 2439, 2567, 0, 0, 0, 2823, 2951,
  3079, 391, 519, 647, 1543, 1671, 7, 903, 1031, 1159, 2055, 2183, 2311, 3207, 3335, 3463, 0, 0, 0, 135, 263, 391, 1287,
  1415, 1543, 4231, 4359, 4487, 7, 135, 263, 4743, 4871, 4999, 2311, 2439, 2567, 0, 0, 0, 2823, 2951, 3079, 391, 519, 647,
  1543, 1671, 7, 903, 1031, 1159, 2055, 2183, 2311, 3207, 3335, 3463, 0, 0, 0, 135, 263, 391, 1287, 1415, 1543, 4231, 4359,
  4487, 7, 135, 263, 4743, 4871, 4999, 2311, 2439, 2567, 0, 0, 0, 2823, 2951, 3079, 391, 519, 647, 1543, 1671, 7, 903,
  1031, 1159, 2055, 2183, 2311, 3207, 3335, 3463, 0, 0, 0, 135, 263, 391, 1287, 1415, 1543, 4231, 4359, 4487, 7, 135, 263,
  4743, 4871, 4999, 2311, 2439, 2567, 0, 0, 0, 2823, 2951, 3079, 391, 519, 647, 1543, 1671, 7, 903, 1031, 1159, 2055, 2183,
  2311, 3207, 3335, 3463, 0, 0, 0, 135, 263, 391, 1287, 1415, 1543, 4231, 4359, 4487, 7, 135, 263, 4743, 4871, 4999, 2311,
  2439, 2567, 0, 0, 0, 2823, 2951, 3079, 391, 519, 647, 1543, 1671, 7, 903, 1031, 1159, 2055, 2183, 2311, 3207, 3335, 3463,
  0, 0, 0, 135, 263, 391, 1287, 1415, 1543, 4231, 4359, 4487, 7, 135, 263, 4743, 4871, 4999, 2311, 2439, 2567, 0, 0,
  0, 2823, 2951, 3079, 391, 519, 647, 1543, 1671, 7, 903, 1031, 1159, 2055, 2183, 2311, 3207, 3335, 3463, 0, 0, 0, 135,
  263, 391, 1287, 1415, 1543, 4231, 4359, 4487, 7, 135, 263, 4743, 4871, 4999, 2311, 2439, 2567, 0, 0, 0, 2823, 2951, 3079,
  391, 519, 647, 1543, 1671, 7, 903, 1031, 1159, 2055, 2183, 2311, 3207, 3335, 3463, 0, 0, 0, 135, 263, 391, 1287, 1415,
  1543, 4231, 4359, 4487, 7, 135, 263, 4743, 4871, 4999, 2311, 2439, 2567, 0, 0, 0, 2823, 2951, 3079, 391, 519, 647, 1543,
  1671, 7, 903, 1031, 1159, 2055, 2183, 2311, 3207, 3335, 3463, 0, 0, 0, 135, 263, 391, 1287, 1415, 1543, 4231, 4359, 4487,
  7, 135, 263, 4743, 4871, 4999, 2311, 2439, 2567, 0, 0, 0, 2823, 2951, 3079, 391, 519, 647, 1543, 1671, 7, 903, 1031,
  1159, 2055, 2183, 2311, 3207, 3335, 3463, 0, 0, 0, 135, 263, 391, 1287, 1415, 1543, 4231, 4359, 4487, 7, 135, 263, 4743,
  4871, 4999, 2311, 2439, 2567, 0, 0, 0, 2823, 2951, 3079, 391, 519, 647, 1543, 1671, 7, 903, 1031, 1159, 2055, 2183, 2311,
  3207, 3335, 3463, 0, 0, 0, 135, 263, 391, 1287, 1415, 1543, 4231, 4359, 4487, 7, 135, 263, 4743, 4871, 4999, 2311, 2439,
  2567, 0, 0, 0, 2823, 2951, 3079, 391, 519, 647, 1543, 1671, 7, 903, 1031, 1159, 2055, 2183, 2311, 3207, 3335, 3463, 0,
  0, 0, 135, 263, 391, 1287, 1415, 1543, 4231, 4359, 4487, 7, 135, 263, 4743, 4871, 4999, 2311, 2439, 2567, 0, 0, 0,
  2823, 2951, 3079, 391, 519, 647, 1543, 1671, 7, 903, 1031, 1159, 2055, 2183, 2311, 3207, 3335, 3463, 0, 0, 0, 135, 263,
  391, 1287, 1415, 1543, 4231, 4359, 4487, 7, 135, 263, 4743, 4871, 4999, 2311, 2439, 2567, 0, 0, 0, 2823, 2951, 3079, 391,
  519, 647, 1543, 1671, 7, 903, 1031, 1159]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem small_prime_7 : ∀ i : Fin 1296,
    finiteRow 7 15 i.val (codes7[i.val]!) = true := by decide +kernel


def codes11 : Array Nat := #[
  0, 0, 0, 132, 260, 388, 0, 0, 0, 132, 260, 388, 0, 0, 29, 1931, 2059, 2187, 2059, 2187, 2315, 132, 260,
  388, 2315, 2443, 2571, 132, 260, 388, 5387, 5515, 11, 0, 0, 0, 11, 139, 267, 139, 267, 395, 5899, 6027, 6155, 395,
  523, 651, 8971, 9099, 9227, 11915, 12043, 12171, 3595, 3723, 3851, 907, 1035, 1163, 3851, 3979, 4107, 3979, 4107, 4235, 0, 0, 0,
  4235, 4363, 4491, 1547, 1675, 1803, 7307, 7435, 7563, 4619, 4747, 4875, 1931, 2059, 2187, 2059, 2187, 2315, 7819, 7947, 8075, 2315, 2443,
  2571, 8075, 8203, 8331, 5387, 5515, 11, 0, 0, 0, 11, 139, 267, 139, 267, 395, 5899, 6027, 6155, 395, 523, 651, 8971,
  9099, 9227, 11915, 12043, 12171, 3595, 3723, 3851, 907, 1035, 1163, 3851, 3979, 4107, 3979, 4107, 4235, 0, 0, 0, 4235, 4363, 4491,
  1547, 1675, 1803, 7307, 7435, 7563, 4619, 4747, 4875, 1931, 2059, 2187, 2059, 2187, 2315, 7819, 7947, 8075, 2315, 2443, 2571, 8075, 8203,
  8331, 5387, 5515, 11, 0, 0, 0, 11, 139, 267, 139, 267, 395, 5899, 6027, 6155, 395, 523, 651, 8971, 9099, 9227, 11915,
  12043, 12171, 3595, 3723, 3851, 907, 1035, 1163, 3851, 3979, 4107, 3979, 4107, 4235, 0, 0, 0, 4235, 4363, 4491, 1547, 1675, 1803,
  7307, 7435, 7563, 4619, 4747, 4875, 1931, 2059, 2187, 2059, 2187, 2315, 7819, 7947, 8075, 2315, 2443, 2571, 8075, 8203, 8331, 5387, 5515,
  11, 0, 0, 0, 11, 139, 267, 139, 267, 395, 5899, 6027, 6155, 395, 523, 651, 8971, 9099, 9227, 11915, 12043, 12171, 3595,
  3723, 3851, 907, 1035, 1163, 3851, 3979, 4107, 3979, 4107, 4235, 0, 0, 0, 4235, 4363, 4491, 1547, 1675, 1803, 7307, 7435, 7563,
  4619, 4747, 4875, 1931, 2059, 2187, 2059, 2187, 2315, 7819, 7947, 8075, 2315, 2443, 2571, 8075, 8203, 8331, 5387, 5515, 11, 0, 0,
  0, 11, 139, 267, 139, 267, 395, 5899, 6027, 6155, 395, 523, 651, 8971, 9099, 9227, 11915, 12043, 12171, 3595, 3723, 3851, 907,
  1035, 1163, 3851, 3979, 4107, 3979, 4107, 4235, 0, 0, 0, 4235, 4363, 4491, 1547, 1675, 1803, 7307, 7435, 7563, 4619, 4747, 4875,
  1931, 2059, 2187, 2059, 2187, 2315, 7819, 7947, 8075, 2315, 2443, 2571, 8075, 8203, 8331, 5387, 5515, 11, 0, 0, 0, 11, 139,
  267, 139, 267, 395, 5899, 6027, 6155, 395, 523, 651, 8971, 9099, 9227, 11915, 12043, 12171, 3595, 3723, 3851, 907, 1035, 1163, 3851,
  3979, 4107, 3979, 4107, 4235, 0, 0, 0, 4235, 4363, 4491, 1547, 1675, 1803, 7307, 7435, 7563, 4619, 4747, 4875, 1931, 2059, 2187,
  2059, 2187, 2315, 7819, 7947, 8075, 2315, 2443, 2571, 8075, 8203, 8331, 5387, 5515, 11, 0, 0, 0, 11, 139, 267, 139, 267,
  395, 5899, 6027, 6155, 395, 523, 651, 8971, 9099, 9227, 11915, 12043, 12171, 3595, 3723, 3851, 907, 1035, 1163, 3851, 3979, 4107, 3979,
  4107, 4235, 0, 0, 0, 4235, 4363, 4491, 1547, 1675, 1803, 7307, 7435, 7563, 4619, 4747, 4875, 1931, 2059, 2187, 2059, 2187, 2315,
  7819, 7947, 8075, 2315, 2443, 2571, 8075, 8203, 8331, 5387, 5515, 11, 0, 0, 0, 11, 139, 267, 139, 267, 395, 5899, 6027,
  6155, 395, 523, 651, 8971, 9099, 9227, 11915, 12043, 12171, 3595, 3723, 3851, 907, 1035, 1163, 3851, 3979, 4107, 3979, 4107, 4235, 0,
  0, 0, 4235, 4363, 4491, 1547, 1675, 1803, 7307, 7435, 7563, 4619, 4747, 4875, 1931, 2059, 2187, 2059, 2187, 2315, 7819, 7947, 8075,
  2315, 2443, 2571, 8075, 8203, 8331, 5387, 5515, 11, 0, 0, 0, 11, 139, 267, 139, 267, 395, 5899, 6027, 6155, 395, 523,
  651, 8971, 9099, 9227, 11915, 12043, 12171, 3595, 3723, 3851, 907, 1035, 1163, 3851, 3979, 4107, 3979, 4107, 4235, 0, 0, 0, 4235,
  4363, 4491, 1547, 1675, 1803, 7307, 7435, 7563, 4619, 4747, 4875, 1931, 2059, 2187, 2059, 2187, 2315, 7819, 7947, 8075, 2315, 2443, 2571,
  8075, 8203, 8331, 5387, 5515, 11, 0, 0, 0, 11, 139, 267, 139, 267, 395, 5899, 6027, 6155, 395, 523, 651, 8971, 9099,
  9227, 11915, 12043, 12171, 3595, 3723, 3851, 907, 1035, 1163, 3851, 3979, 4107, 3979, 4107, 4235, 0, 0, 0, 4235, 4363, 4491, 1547,
  1675, 1803, 7307, 7435, 7563, 4619, 4747, 4875, 1931, 2059, 2187, 2059, 2187, 2315, 7819, 7947, 8075, 2315, 2443, 2571, 8075, 8203, 8331,
  5387, 5515, 11, 0, 0, 0, 11, 139, 267, 139, 267, 395, 5899, 6027, 6155, 395, 523, 651, 8971, 9099, 9227, 11915, 12043,
  12171, 3595, 3723, 3851, 907, 1035, 1163, 3851, 3979, 4107, 3979, 4107, 4235, 0, 0, 0, 4235, 4363, 4491, 1547, 1675, 1803, 7307,
  7435, 7563, 4619, 4747, 4875, 1931, 2059, 2187, 2059, 2187, 2315, 7819, 7947, 8075, 2315, 2443, 2571, 8075, 8203, 8331, 5387, 5515, 11,
  0, 0, 0, 11, 139, 267, 139, 267, 395, 5899, 6027, 6155, 395, 523, 651, 8971, 9099, 9227, 11915, 12043, 12171, 3595, 3723,
  3851, 907, 1035, 1163, 3851, 3979, 4107, 3979, 4107, 4235, 0, 0, 0, 4235, 4363, 4491, 1547, 1675, 1803, 7307, 7435, 7563, 4619,
  4747, 4875, 1931, 2059, 2187, 2059, 2187, 2315, 7819, 7947, 8075, 2315, 2443, 2571, 8075, 8203, 8331, 5387, 5515, 11, 0, 0, 0,
  11, 139, 267, 139, 267, 395, 5899, 6027, 6155, 395, 523, 651, 8971, 9099, 9227, 11915, 12043, 12171, 3595, 3723, 3851, 907, 1035,
  1163, 3851, 3979, 4107, 3979, 4107, 4235, 0, 0, 0, 4235, 4363, 4491, 1547, 1675, 1803, 7307, 7435, 7563, 4619, 4747, 4875, 1931,
  2059, 2187, 2059, 2187, 2315, 7819, 7947, 8075, 2315, 2443, 2571, 8075, 8203, 8331, 5387, 5515, 11, 0, 0, 0, 11, 139, 267,
  139, 267, 395, 5899, 6027, 6155, 395, 523, 651, 8971, 9099, 9227, 11915, 12043, 12171, 3595, 3723, 3851, 907, 1035, 1163, 3851, 3979,
  4107, 3979, 4107, 4235, 0, 0, 0, 4235, 4363, 4491, 1547, 1675, 1803, 7307, 7435, 7563, 4619, 4747, 4875, 1931, 2059, 2187, 2059,
  2187, 2315, 7819, 7947, 8075, 2315, 2443, 2571, 8075, 8203, 8331, 5387, 5515, 11, 0, 0, 0, 11, 139, 267, 139, 267, 395,
  5899, 6027, 6155, 395, 523, 651, 8971, 9099, 9227, 11915, 12043, 12171, 3595, 3723, 3851, 907, 1035, 1163, 3851, 3979, 4107, 3979, 4107,
  4235, 0, 0, 0, 4235, 4363, 4491, 1547, 1675, 1803, 7307, 7435, 7563, 4619, 4747, 4875, 1931, 2059, 2187, 2059, 2187, 2315, 7819,
  7947, 8075, 2315, 2443, 2571, 8075, 8203, 8331, 5387, 5515, 11, 0, 0, 0, 11, 139, 267, 139, 267, 395, 5899, 6027, 6155,
  395, 523, 651, 8971, 9099, 9227, 11915, 12043, 12171, 3595, 3723, 3851, 907, 1035, 1163, 3851, 3979, 4107, 3979, 4107, 4235, 0, 0,
  0, 4235, 4363, 4491, 1547, 1675, 1803, 7307, 7435, 7563, 4619, 4747, 4875, 1931, 2059, 2187, 2059, 2187, 2315, 7819, 7947, 8075, 2315,
  2443, 2571, 8075, 8203, 8331, 5387, 5515, 11, 0, 0, 0, 11, 139, 267, 139, 267, 395, 5899, 6027, 6155, 395, 523, 651,
  8971, 9099, 9227, 11915, 12043, 12171, 3595, 3723, 3851, 907, 1035, 1163, 3851, 3979, 4107, 3979, 4107, 4235]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem small_prime_11 : ∀ i : Fin 1122,
    finiteRow 11 105 i.val (codes11[i.val]!) = true := by decide +kernel


def codes13 : Array Nat := #[
  0, 0, 0, 132, 260, 388, 3853, 3981, 4109, 11661, 11789, 11917, 2829, 2957, 3085, 3981, 4109, 4237, 5133, 5261, 5389, 9613, 9741,
  9869, 7437, 7565, 7693, 1933, 2061, 2189, 13069, 13197, 13, 909, 1037, 1165, 2061, 2189, 2317, 0, 0, 0, 7693, 7821, 7949, 15501,
  15629, 15757, 13, 141, 269, 7821, 7949, 8077, 2317, 2445, 2573, 141, 269, 397, 4621, 4749, 4877, 5773, 5901, 6029, 3597, 3725, 3853,
  4749, 4877, 5005, 5901, 6029, 6157, 397, 525, 653, 0, 0, 0, 9357, 9485, 9613, 3853, 3981, 4109, 11661, 11789, 11917, 2829, 2957,
  3085, 3981, 4109, 4237, 5133, 5261, 5389, 9613, 9741, 9869, 7437, 7565, 7693, 1933, 2061, 2189, 13069, 13197, 13, 909, 1037, 1165, 2061,
  2189, 2317, 0, 0, 0, 7693, 7821, 7949, 15501, 15629, 15757, 13, 141, 269, 7821, 7949, 8077, 2317, 2445, 2573, 141, 269, 397,
  4621, 4749, 4877, 5773, 5901, 6029, 3597, 3725, 3853, 4749, 4877, 5005, 5901, 6029, 6157, 397, 525, 653, 0, 0, 0, 9357, 9485,
  9613, 3853, 3981, 4109, 11661, 11789, 11917, 2829, 2957, 3085, 3981, 4109, 4237, 5133, 5261, 5389, 9613, 9741, 9869, 7437, 7565, 7693, 1933,
  2061, 2189, 13069, 13197, 13, 909, 1037, 1165, 2061, 2189, 2317, 0, 0, 0, 7693, 7821, 7949, 15501, 15629, 15757, 13, 141, 269,
  7821, 7949, 8077, 2317, 2445, 2573, 141, 269, 397, 4621, 4749, 4877, 5773, 5901, 6029, 3597, 3725, 3853, 4749, 4877, 5005, 5901, 6029,
  6157, 397, 525, 653, 0, 0, 0, 9357, 9485, 9613, 3853, 3981, 4109, 11661, 11789, 11917, 2829, 2957, 3085, 3981, 4109, 4237, 5133,
  5261, 5389, 9613, 9741, 9869, 7437, 7565, 7693, 1933, 2061, 2189, 13069, 13197, 13, 909, 1037, 1165, 2061, 2189, 2317, 0, 0, 0,
  7693, 7821, 7949, 15501, 15629, 15757, 13, 141, 269, 7821, 7949, 8077, 2317, 2445, 2573, 141, 269, 397, 4621, 4749, 4877, 5773, 5901,
  6029, 3597, 3725, 3853, 4749, 4877, 5005, 5901, 6029, 6157, 397, 525, 653, 0, 0, 0, 9357, 9485, 9613, 3853, 3981, 4109, 11661,
  11789, 11917, 2829, 2957, 3085, 3981, 4109, 4237, 5133, 5261, 5389, 9613, 9741, 9869, 7437, 7565, 7693]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem small_prime_13 : ∀ i : Fin 339,
    finiteRow 13 1155 i.val (codes13[i.val]!) = true := by decide +kernel


def codes17 : Array Nat := #[
  0, 0, 0, 913, 1041, 1169, 8465, 8593, 17, 7313, 7441, 7569, 10513, 10641, 10769, 9361, 9489, 9617, 3857, 3985, 4113, 15761, 15889,
  16017, 5905, 6033, 6161, 401, 529, 657, 3601, 3729, 3857, 15505, 15633, 15761, 10001, 10129, 10257, 145, 273, 401, 7697, 7825, 7953, 10897,
  11025, 11153, 5393, 5521, 5649, 0, 0, 0, 7441, 7569, 7697, 1937, 2065, 2193, 5137, 5265, 5393, 3985, 4113, 4241, 2833, 2961, 3089,
  10385, 10513, 10641, 9233, 9361, 9489, 8081, 8209, 8337, 11281, 11409, 11537, 5777, 5905, 6033, 4625, 4753, 4881, 7825, 7953, 8081, 2321, 2449,
  2577, 18577, 18705, 18833, 17, 145, 273, 11921, 12049, 12177, 0, 0, 0]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem small_prime_17 : ∀ i : Fin 105,
    finiteRow 17 15015 i.val (codes17[i.val]!) = true := by decide +kernel


def codes19 : Array Nat := #[
  0, 0, 0, 11923, 12051, 12179, 16659, 16787, 16915, 1939, 2067, 2195, 6675, 6803, 6931, 16275, 16403, 16531]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem small_prime_19 : ∀ i : Fin 18,
    finiteRow 19 255255 i.val (codes19[i.val]!) = true := by decide +kernel


def codes23 : Array Nat := #[
  0, 0, 0, 34199, 34327, 34455]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem small_prime_23 : ∀ i : Fin 6,
    finiteRow 23 4849845 i.val (codes23[i.val]!) = true := by decide +kernel


end OMA.EricksonBoundary

namespace OMA.EricksonBoundary

/-- Exactly the arithmetic input of the finite-to-infinite triangle transfer. -/
def TriangleGoal (c m : Nat) : Prop :=
  ∃ p L e d : Nat, 0 < p ∧ L%2=1 ∧ d ≤ L ∧ c=p*(3*L+e)+d+1 ∧
    3*L+e+d+1 < m ∧ p*(L+e)+d+1 < m ∧ ∀ i, 2 ≤ i → i ≤ p → ¬i ∣ m-1-d

private theorem factorial_eq (n : Nat) : factorial n=n.factorial := by
  induction n with
  | zero => rfl
  | succ n h => simp only [factorial,Nat.factorial_succ,h]

theorem finite_gives_triangle {c m p d : Nat} (valid : triangleParams c m p d) :
    TriangleGoal c m := by
  let b := (c-1-d)/p
  let L := 2*((b/3-1)/2)+1
  let e := b-3*L
  change 2 ≤ p ∧ 0 < L ∧ L % 2 = 1 ∧ d ≤ L ∧ e ≤ 5 ∧ b = 3*L+e ∧
    c = p*b+d+1 ∧ b+d+1 < m ∧ p*(L+e)+d+1 < m ∧
    (m-1-d).gcd (factorial p) = 1 at valid
  obtain ⟨hp,_,odd,markers,_,division,colors,fewL,fewR,co⟩ := valid
  refine ⟨p,L,e,d,by omega,odd,markers,?_,by omega,fewR,?_⟩
  · simpa only [← division] using colors
  · intro i two top hit
    have fi : i ∣ factorial p := by
      rw [factorial_eq]
      exact Nat.dvd_factorial (by omega) top
    have both := Nat.dvd_gcd hit fi
    rw [co] at both
    have := Nat.le_of_dvd (by decide : 0 < 1) both
    omega

theorem triangle_of_sieve {p N m c g : Nat} (least : LeastMissing g p)
    (cfg : SieveParameters p N) (big : 4*p^2*(N+1) ≤ g)
    (cg : c=m+g) (twice : 2*g ≤ c) (near : c ≤ 2*m) (gm : g ≤ m) :
    TriangleGoal c m := by
  obtain ⟨prime,odd,missing,_⟩ := least
  have p3 : 3 ≤ p := by have := prime.two_le; omega
  let r := (c-1)%p
  obtain ⟨h,hN,sifted⟩ := sifted_markers cfg r m
  let d := r+p*h
  obtain ⟨b,L,e,_,odd,_,markers,dm,divides,decomp,palette,left,right⟩ :=
    realize_sieved_marker p3 big twice near gm hN
  refine ⟨p,L,e,d,by omega,odd,markers,?_,?_,right,?_⟩
  · simpa only [← decomp] using palette
  · simpa only [← decomp] using left
  · exact no_divisor missing cg dm divides sifted

end OMA.EricksonBoundary

namespace Erickson.TriangleDirections

private theorem fin_ext {L : Nat} {x y : Fin L} (hv : x.val=y.val) : x=y := by
  cases x; cases y; cases hv; rfl

/-- Subtract one residue using its representative between zero and L−1. -/
def back {L : Nat} (x h : Fin L) : Fin L :=
  ⟨if h.val ≤ x.val then x.val-h.val else L+x.val-h.val, by
    have := x.isLt
    have := h.isLt
    split <;> omega⟩

theorem back_left {L : Nat} (h x y : Fin L) (e : back x h=back y h) : x=y := by
  apply fin_ext
  have he := congrArg Fin.val e
  have hx := x.isLt
  have hy := y.isLt
  have hh := h.isLt
  simp only [back] at he
  split at he <;> split at he <;> omega

theorem back_right {L : Nat} (x h g : Fin L) (e : back x h=back x g) : h=g := by
  apply fin_ext
  have he := congrArg Fin.val e
  have hx := x.isLt
  have hh := h.isLt
  have hg := g.isLt
  simp only [back] at he
  split at he <;> split at he <;> omega

def twice {L : Nat} (h : Fin L) : Fin L :=
  ⟨if 2*h.val < L then 2*h.val else 2*h.val-L, by
    have := h.isLt
    split <;> omega⟩

theorem twice_inj {L : Nat} (odd : L%2=1) (h g : Fin L)
    (e : twice h=twice g) : h=g := by
  apply fin_ext
  have he := congrArg Fin.val e
  have hh := h.isLt
  have hg := g.isLt
  simp only [twice] at he
  split at he <;> split at he <;> omega

theorem back_twice {L : Nat} (x h : Fin L) : back (back x h) h=back x (twice h) := by
  apply fin_ext
  have hx := x.isLt
  have hh := h.isLt
  simp only [back,twice]
  by_cases a : h.val ≤ x.val <;> by_cases b : 2*h.val < L <;>
    simp only [a,b,↓reduceIte] <;> (first | rfl | (split <;> split <;> omega))

/-- Three cyclic layers and e isolated vertices. -/
abbrev Side (L e : Nat) := Sum (Sum (Fin L) (Sum (Fin L) (Fin L))) (Fin e)

/-- In direction h the three vertices with the same cyclic label form a triangle. -/
def label {L e : Nat} (h : Fin L) : Side L e → Sum (Fin L) (Fin e)
  | .inl (.inl x) => .inl x
  | .inl (.inr (.inl x)) => .inl (back x h)
  | .inl (.inr (.inr x)) => .inl (back (back x h) h)
  | .inr x => .inr x

private theorem first_second {L : Nat} (x y h g : Fin L)
    (a : x=back y h) (b : x=back y g) : h=g := back_right y h g (a.symm.trans b)

private theorem first_third {L : Nat} (odd : L%2=1) (x y h g : Fin L)
    (a : x=back (back y h) h) (b : x=back (back y g) g) : h=g := by
  rw [back_twice] at a b
  exact twice_inj odd h g (back_right y _ _ (a.symm.trans b))

private theorem second_third {L : Nat} (x y h g : Fin L)
    (a : back x h=back (back y h) h) (b : back x g=back (back y g) g) : h=g :=
  first_second x y h g (back_left h _ _ a) (back_left g _ _ b)

/-- Distinct vertices share a triangle in at most one direction. -/
theorem unique_direction {L e : Nat} (odd : L%2=1) (u v : Side L e) (uv : u≠v)
    (h g : Fin L) (a : label h u=label h v) (b : label g u=label g v) : h=g := by
  rcases u with ((x|(x|x))|x) <;> rcases v with ((y|(y|y))|y) <;>
    simp only [ne_eq,label,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq] at a b uv
  all_goals first
    | exact False.elim a
    | exact False.elim (uv a)
    | exact False.elim (uv (back_left h _ _ a))
    | exact False.elim (uv (back_left h _ _ (back_left h _ _ a)))
    | exact first_second _ _ _ _ a b
    | exact first_second _ _ _ _ a.symm b.symm
    | exact first_third odd _ _ _ _ a b
    | exact first_third odd _ _ _ _ a.symm b.symm
    | exact second_third _ _ _ _ a b
    | exact second_third _ _ _ _ a.symm b.symm

end Erickson.TriangleDirections

namespace Erickson.TriangleDirections
open Finset

/-- A nonbackground edge in the cyclic layers has its unique direction as its color. -/
noncomputable def marker {L e d : ℕ} (hd : d ≤ L) (x y : Side L e) : Option (Fin d) :=
  open Classical in
  if a : ∃ h : Fin d, label (Fin.castLE hd h) x=label (Fin.castLE hd h) y
  then some a.choose else none

theorem marker_hit {L e d : ℕ} (odd : L%2=1) (hd : d ≤ L) {x y : Side L e}
    (xy : x≠y) (h : Fin d) (same : label (Fin.castLE hd h) x=label (Fin.castLE hd h) y) :
    marker hd x y=some h := by
  classical
  have ex : ∃ g : Fin d, label (Fin.castLE hd g) x=label (Fin.castLE hd g) y := ⟨h,same⟩
  simp only [marker,dif_pos ex,Option.some.injEq]
  have direction := unique_direction odd x y xy _ _ ex.choose_spec same
  exact Fin.ext (congrArg (fun t : Fin L => t.val) direction)

theorem marker_symmetric {L e d : ℕ} (odd : L%2=1) (hd : d ≤ L) (x y : Side L e) :
    marker hd x y=marker hd y x := by
  classical
  by_cases xy : x=y
  · subst y; rfl
  by_cases ex : ∃ g : Fin d, label (Fin.castLE hd g) x=label (Fin.castLE hd g) y
  · obtain ⟨h,same⟩ := ex
    rw [marker_hit odd hd xy h same,marker_hit odd hd (Ne.symm xy) h same.symm]
  · have ey : ¬∃ g : Fin d, label (Fin.castLE hd g) y=label (Fin.castLE hd g) x := by
      rintro ⟨g,gg⟩
      exact ex ⟨g,gg.symm⟩
    simp [marker,ex,ey]

noncomputable def markersSeen {L e d : ℕ} (hd : d ≤ L) (T : Finset (Side L e)) : Finset (Fin d) :=
  open Classical in
  (((T ×ˢ T).filter fun xy => xy.1≠xy.2).image fun xy => marker hd xy.1 xy.2).eraseNone

theorem mem_markersSeen {L e d : ℕ} (hd : d ≤ L) (T : Finset (Side L e)) (h : Fin d) :
    h∈markersSeen hd T ↔ ∃ x∈T, ∃ y∈T, x≠y ∧ marker hd x y=some h := by
  classical
  simp only [markersSeen,mem_eraseNone,mem_image,mem_filter,mem_product,Prod.exists]
  constructor
  · rintro ⟨x,y,⟨⟨hx,hy⟩,ne⟩,eq⟩
    exact ⟨x,hx,y,hy,ne,eq⟩
  · rintro ⟨x,hx,y,hy,ne,eq⟩
    exact ⟨x,y,⟨⟨hx,hy⟩,ne⟩,eq⟩

/-- The L+e labels force two selected vertices to reveal each marker. -/
theorem all_markers_seen {L e d : ℕ} (odd : L%2=1) (hd : d ≤ L) (T : Finset (Side L e))
    (large : L+e < T.card) : markersSeen hd T=univ := by
  classical
  apply eq_univ_of_forall
  intro h
  let f := label (e:=e) (Fin.castLE hd h)
  have size : (univ : Finset (Fin L ⊕ Fin e)).card < T.card := by simpa using large
  obtain ⟨x,hx,y,hy,xy,same⟩ := exists_ne_map_eq_of_card_lt_of_maps_to size
    (fun x (_ : x∈T) => mem_univ (f x))
  exact (mem_markersSeen hd T h).mpr ⟨x,hx,y,hy,xy,marker_hit odd hd xy h same⟩

end Erickson.TriangleDirections

namespace Erickson.TriangleDirections
open Finset

abbrev Vertex (p L e : ℕ) := Option (Fin p ⊕ Side L e)
abbrev Shade (p L e d : ℕ) := Option ((Fin p × Side L e) ⊕ Fin d)

noncomputable def edge {p L e d : ℕ} (hd : d ≤ L) : Vertex p L e → Vertex p L e → Shade p L e d
  | some (.inl i),some (.inr j) => some (.inl (i,j))
  | some (.inr j),some (.inl i) => some (.inl (i,j))
  | some (.inr x),some (.inr y) => (marker hd x y).map Sum.inr
  | _,_ => none

theorem edge_sym {p L e d : ℕ} (odd : L%2=1) (hd : d ≤ L) (x y : Vertex p L e) :
    edge hd x y=edge hd y x := by
  rcases x with _|(i|x) <;> rcases y with _|(j|y) <;>
    first | rfl | exact congrArg (Option.map Sum.inr) (marker_symmetric odd hd _ _)

noncomputable def pal {p L e d : ℕ} (hd : d ≤ L) (U : Finset (Vertex p L e)) :
    Finset (Shade p L e d) :=
  open Classical in
  insert (edge hd none none) (((U ×ˢ U).filter fun xy => xy.1≠xy.2).image fun xy => edge hd xy.1 xy.2)

noncomputable def leftPart {p L e : ℕ} (U : Finset (Vertex p L e)) : Finset (Fin p) :=
  open Classical in univ.filter fun i => some (.inl i)∈U

noncomputable def rightPart {p L e : ℕ} (U : Finset (Vertex p L e)) : Finset (Side L e) :=
  open Classical in univ.filter fun j => some (.inr j)∈U

/-- The palette consists of the background, every selected cross edge, and exactly the
marker colors on the selected right-hand vertices. -/
theorem pal_eq {p L e d : ℕ} (hd : d ≤ L) (U : Finset (Vertex p L e)) :
    pal hd U=(((leftPart U ×ˢ rightPart U).disjSum (markersSeen hd (rightPart U))).insertNone) := by
  classical
  let S := leftPart U
  let T := rightPart U
  let G := ((S ×ˢ T).disjSum (markersSeen hd T)).insertNone
  have left_mem (k : Shade p L e d) : k∈pal hd U ↔
      k=none ∨ ∃ x∈U, ∃ y∈U, x≠y ∧ edge hd x y=k :=
    OMA.R_opg_exact_colorings_of_graphs_R2_H1_R1.pal_mem (edge hd) (edge hd none none) k U
  ext k
  change k∈pal hd U ↔ k∈G
  rw [left_mem]
  constructor
  · rintro (rfl | ⟨x,hx,y,hy,xy,rfl⟩)
    · exact none_mem_insertNone
    · have cross (a : Fin p) (b : Side L e)
          (ha : some (.inl a : Fin p ⊕ Side L e)∈U) (hb : some (.inr b : Fin p ⊕ Side L e)∈U) :
          some (Sum.inl (a,b))∈G := by simp [G,S,T,leftPart,rightPart,ha,hb]
      have inside (a b : Side L e) (ha : some (.inr a : Fin p ⊕ Side L e)∈U)
          (hb : some (.inr b : Fin p ⊕ Side L e)∈U) (ne : a≠b) :
          (marker hd a b).map Sum.inr∈G := by
        cases hm : marker hd a b with
        | none => exact none_mem_insertNone
        | some h =>
          simp only [Option.map_some,G,some_mem_insertNone,inr_mem_disjSum,mem_markersSeen]
          exact ⟨a,by simpa [T,rightPart] using ha,b,by simpa [T,rightPart] using hb,ne,hm⟩
      rcases x with _|(a|a) <;> rcases y with _|(b|b) <;>
        first | exact none_mem_insertNone | exact cross _ _ hx hy | exact cross _ _ hy hx
              | exact inside _ _ hx hy (fun eq => xy (by rw [eq]))
  · intro hk
    rcases k with _|(⟨a,b⟩|h)
    · exact Or.inl rfl
    · obtain ⟨ha,hb⟩ : some (.inl a : Fin p ⊕ Side L e)∈U ∧ some (.inr b : Fin p ⊕ Side L e)∈U := by
        simpa only [G,some_mem_insertNone,inl_mem_disjSum,mem_product,S,T,leftPart,rightPart,
          mem_filter,mem_univ,true_and] using hk
      exact Or.inr ⟨_,ha,_,hb,by simp,rfl⟩
    · simp only [G,some_mem_insertNone,inr_mem_disjSum,mem_markersSeen,T,rightPart,
        mem_filter,mem_univ,true_and] at hk
      obtain ⟨x,hx,y,hy,xy,hm⟩ := hk
      exact Or.inr ⟨_,hx,_,hy,by simpa using xy,by simp [edge,hm]⟩

theorem side_card (L e : ℕ) : Fintype.card (Side L e)=3*L+e := by
  simp only [Side,Fintype.card_sum,Fintype.card_fin]
  omega

/-- This finite exact coloring avoids m under an entirely arithmetic exclusion test. -/
theorem triangle_pattern {p L e d m : ℕ} (odd : L%2=1) (hd : d ≤ L)
    (few_left : 3*L+e+d+1 < m)
    (few_right : p*(L+e)+d+1 < m)
    (reject : ∀ i : ℕ, 2 ≤ i → i ≤ p → ¬ i ∣ m-1-d) :
    (pal (p:=p) (e:=e) hd univ=univ) ∧
      ∀ U : Finset (Vertex p L e), (pal hd U).card≠m := by
  classical
  constructor
  · rw [pal_eq]
    have hl : leftPart (univ : Finset (Vertex p L e))=univ := by simp [leftPart]
    have hr : rightPart (univ : Finset (Vertex p L e))=univ := by simp [rightPart]
    rw [hl,hr,all_markers_seen odd hd univ (by rw [card_univ,side_card]; omega)]
    ext v
    rcases v with _|(⟨a,b⟩|h) <;> simp
  · intro U hm
    rw [pal_eq] at hm
    simp only [card_insertNone,card_disjSum,card_product] at hm
    let i := (leftPart U).card
    let j := (rightPart U).card
    let k := (markersSeen hd (rightPart U)).card
    change i*j+k+1=m at hm
    have ip : i ≤ p := by simpa [i] using (leftPart U).card_le_univ
    have jb : j ≤ 3*L+e := (rightPart U).card_le_univ.trans_eq (side_card L e)
    have kd : k ≤ d := by simpa [k] using (markersSeen hd (rightPart U)).card_le_univ
    have two : 2 ≤ i := by
      by_contra hi
      have h := Nat.mul_le_mul (show i ≤ 1 by omega) jb
      simp only [Nat.one_mul] at h
      omega
    have many : L+e < j := by
      by_contra h
      have h' := Nat.mul_le_mul ip (show j ≤ L+e by omega)
      omega
    have full : k=d := by
      simp [k,all_markers_seen odd hd (rightPart U) many]
    exact reject i two ip ⟨j,by omega⟩

end Erickson.TriangleDirections

namespace Erickson.TriangleDirections
open Finset
open OMA.R_opg_exact_colorings_of_graphs_R2
open OMA.R_opg_exact_colorings_of_graphs_R2_H1_R1

/-- Transfer the finite triangle construction to an exact coloring of the countable complete graph. -/
theorem avoid_by_triangles {p L e d c m : ℕ} (hp : 0 < p) (odd : L%2=1) (hd : d ≤ L)
    (hc : c=p*(3*L+e)+d+1) (few_left : 3*L+e+d+1 < m)
    (few_right : p*(L+e)+d+1 < m)
    (reject : ∀ i : ℕ, 2 ≤ i → i ≤ p → ¬i ∣ m-1-d) :
    ¬ OMA.S_opg_exact_colorings_of_graphs.P c m := by
  classical
  apply avoid_iff_finite.mpr
  refine transfer (V:=Fin p ⊕ Side L e) (C:=Shade p L e d) ?_ ?_ (edge hd) (edge_sym odd hd) ?_
  · simp only [Fintype.card_sum,Fintype.card_fin,side_card]
    have ha := Nat.le_mul_of_pos_right p (show 0 < 3*L+e by omega)
    have hb := Nat.le_mul_of_pos_left (3*L+e) hp
    omega
  · have layers : L + (L + L) + e = 3 * L + e := by omega
    have count : p * (L + (L + L) + e) = p * (3 * L + e) :=
      congrArg (fun n : ℕ => p * n) layers
    simp only [Shade,Fintype.card_option,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,side_card]
    omega
  · change pal hd univ=univ ∧ ∀ U : Finset (Vertex p L e), none∈U → (pal hd U).card≠m
    obtain ⟨all,avoid⟩ := triangle_pattern odd hd few_left few_right reject
    exact ⟨all,fun U _ => avoid U⟩

end Erickson.TriangleDirections

/-! Exact marked-rectangle and homogeneous-class checks remaining after FiniteTriangle.
The marked arithmetic comes from @i-qedaudit's parent. The homogeneous
coloring modes come from @ordinarybob's finite construction, note 1154903. -/
namespace OMA.EricksonBoundary

structure MarkedCase where
  c : Nat
  m : Nat
  a : Nat
  b : Nat
  r : Nat
  s : Nat
  qa : Bool
  qb : Bool
deriving Inhabited

def sideLo (q : Bool) (n r i : Nat) : Nat :=
  if q then (if i = 0 then 0 else 1) else i+r-n

def sideHi (q : Bool) (r i : Nat) : Nat :=
  if q then (if i = 0 then 0 else 1) else min i r

def markedEntry (w : MarkedCase) : Bool :=
  decide (0 < w.a ∧ 0 < w.b ∧ w.r ≤ w.a ∧ w.s ≤ w.b ∧ w.c = w.a*w.b+(w.r+w.s)+1) &&
  (!w.qa || decide (w.r=1)) && (!w.qb || decide (w.s=1)) &&
  (List.range (w.a+1)).all fun i =>
    (List.range (w.b+1)).all fun j =>
      let lo := i*j+sideLo w.qa w.a w.r i+sideLo w.qb w.b w.s j+1
      let hi := i*j+sideHi w.qa w.r i+sideHi w.qb w.s j+1
      decide (w.m < lo ∨ hi < w.m)

def markedCases : Array MarkedCase := #[
  ⟨12, 7, 1, 5, 1, 5, true, false⟩,
  ⟨15, 8, 3, 4, 1, 1, true, true⟩,
  ⟨16, 9, 1, 7, 1, 7, true, false⟩,
  ⟨18, 10, 3, 5, 1, 1, true, true⟩,
  ⟨21, 11, 2, 6, 2, 6, false, false⟩,
  ⟨24, 13, 1, 11, 1, 11, true, false⟩,
  ⟨27, 14, 3, 8, 1, 1, true, true⟩,
  ⟨28, 15, 1, 13, 1, 13, true, false⟩,
  ⟨32, 16, 5, 6, 0, 1, false, true⟩,
  ⟨33, 17, 5, 6, 1, 1, true, true⟩,
  ⟨36, 19, 3, 8, 3, 8, false, false⟩,
  ⟨42, 22, 3, 13, 1, 1, true, true⟩,
  ⟨44, 22, 4, 8, 3, 8, false, false⟩,
  ⟨45, 23, 5, 8, 4, 0, false, false⟩,
  ⟨46, 23, 5, 9, 0, 0, false, false⟩,
  ⟨47, 24, 5, 9, 0, 1, false, true⟩,
  ⟨48, 25, 5, 9, 1, 1, true, true⟩,
  ⟨18, 9, 4, 4, 0, 1, false, true⟩,
  ⟨19, 10, 4, 4, 1, 1, true, true⟩,
  ⟨20, 11, 3, 5, 0, 4, false, false⟩,
  ⟨25, 13, 4, 4, 4, 4, false, false⟩,
  ⟨26, 14, 5, 5, 0, 0, false, false⟩,
  ⟨36, 18, 5, 7, 0, 0, false, false⟩,
  ⟨37, 19, 5, 7, 0, 1, false, true⟩,
  ⟨38, 20, 5, 7, 1, 1, true, true⟩,
  ⟨49, 25, 4, 9, 3, 9, false, false⟩,
  ⟨50, 26, 5, 9, 4, 0, false, false⟩,
  ⟨55, 28, 4, 13, 1, 1, true, true⟩,
  ⟨56, 29, 1, 27, 1, 27, true, false⟩,
  ⟨72, 36, 5, 14, 0, 1, false, true⟩,
  ⟨73, 37, 5, 14, 1, 1, true, true⟩,
  ⟨84, 42, 9, 9, 1, 1, true, true⟩,
  ⟨85, 43, 4, 16, 4, 16, false, false⟩,
  ⟨108, 54, 7, 15, 1, 1, true, true⟩,
  ⟨169, 85, 9, 16, 9, 15, false, false⟩,
  ⟨170, 86, 13, 13, 0, 0, false, false⟩,
  ⟨230, 116, 7, 28, 6, 27, false, false⟩,
  ⟨30, 15, 4, 7, 0, 1, false, true⟩,
  ⟨31, 16, 4, 7, 1, 1, true, true⟩,
  ⟨32, 17, 3, 7, 3, 7, false, false⟩,
  ⟨62, 32, 7, 7, 6, 6, false, false⟩,
  ⟨182, 92, 7, 22, 6, 21, false, false⟩,
  ⟨240, 120, 7, 34, 0, 1, false, true⟩,
  ⟨241, 121, 7, 34, 1, 1, true, true⟩,
  ⟨242, 122, 9, 26, 7, 0, false, false⟩,
  ⟨360, 180, 7, 51, 0, 2, false, false⟩,
  ⟨361, 181, 7, 51, 1, 2, true, false⟩,
  ⟨421, 211, 7, 52, 6, 50, false, false⟩,
  ⟨422, 212, 9, 46, 7, 0, false, false⟩,
  ⟨840, 420, 9, 93, 0, 2, false, false⟩,
  ⟨841, 421, 9, 93, 1, 2, true, false⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem marked_cases_checked : ∀ i : Fin 51, markedEntry (markedCases[i.val]!) = true := by
  decide +kernel

structure HomogeneousCase where
  c : Nat
  m : Nat
  a : Nat
  b : Nat
  innerA : Nat
  tailA : Nat
  innerB : Nat
  tailB : Nat
  between : Nat
deriving Inhabited

def pickMode (mode count : Nat) : Nat :=
  if mode=0 then 0 else if mode=1 then min 1 count else count

def homogeneousColors (w : HomogeneousCase) (i j : Nat) : Nat :=
  1 + pickMode w.innerA (i*(i-1)/2) + pickMode w.tailA i +
  pickMode w.innerB (j*(j-1)/2) + pickMode w.tailB j + pickMode w.between (i*j)

def homogeneousEntry (w : HomogeneousCase) : Bool :=
  decide (homogeneousColors w w.a w.b = w.c) &&
  (List.range (w.a+1)).all fun i =>
    (List.range (w.b+1)).all fun j =>
      decide (homogeneousColors w i j ≠ w.m)

def homogeneousCases : Array HomogeneousCase := #[
  ⟨11, 6, 2, 2, 1, 2, 1, 2, 2⟩,
  ⟨12, 6, 3, 2, 1, 2, 0, 1, 2⟩,
  ⟨13, 7, 3, 2, 2, 0, 1, 2, 2⟩,
  ⟨14, 8, 3, 2, 1, 2, 1, 2, 2⟩,
  ⟨20, 10, 3, 3, 1, 2, 2, 2, 2⟩,
  ⟨22, 11, 5, 3, 0, 0, 2, 2, 2⟩,
  ⟨23, 12, 4, 3, 0, 2, 2, 2, 2⟩,
  ⟨24, 12, 4, 3, 1, 2, 2, 2, 2⟩,
  ⟨35, 18, 5, 3, 2, 2, 1, 2, 2⟩,
  ⟨48, 24, 6, 4, 2, 2, 1, 1, 2⟩,
  ⟨60, 30, 6, 6, 1, 1, 2, 2, 2⟩,
  ⟨61, 31, 11, 2, 2, 1, 1, 2, 1⟩,
  ⟨74, 38, 6, 6, 2, 1, 2, 2, 2⟩,
  ⟨109, 55, 12, 3, 2, 0, 2, 2, 2⟩,
  ⟨110, 56, 12, 3, 2, 1, 2, 2, 2⟩,
  ⟨168, 84, 13, 5, 2, 2, 2, 1, 2⟩,
  ⟨180, 90, 11, 8, 2, 0, 2, 2, 2⟩,
  ⟨181, 91, 10, 9, 2, 0, 2, 2, 2⟩,
  ⟨420, 210, 16, 13, 2, 0, 2, 2, 2⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem homogeneous_cases_checked : ∀ i : Fin 19,
    homogeneousEntry (homogeneousCases[i.val]!) = true := by decide +kernel


end OMA.EricksonBoundary

namespace OMA.EricksonBoundary

/- Every entry of the finite exception list is handled by the signed
parent's marked construction or one of the explicit two-class palettes. -/
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem residual_coverage : ∀ i : Fin 70,
    (∃ j : Fin 51, let w := markedCases[j.val]!
       (w.c,w.m) = finiteExceptions[i.val]!) ∨
    (∃ j : Fin 19, let w := homogeneousCases[j.val]!
       (w.c,w.m) = finiteExceptions[i.val]!) := by
  decide +kernel

end OMA.EricksonBoundary

namespace OMA.EricksonBoundary

def ParentConstraint (c m : Nat) : Prop :=
  let possible := fun (q : Bool) (n k i u : Nat) =>
    if q then u = (if i = 0 then 0 else 1) else
      u ≤ i ∧ u ≤ k ∧ i + k ≤ n + u
  ∀ (a b r s : Nat) (qa qb : Bool), 0 < a → 0 < b → r ≤ a → s ≤ b →
    c = a*b+(r+s)+1 → (qa = true → r = 1) → (qb = true → s = 1) →
    ∃ i ≤ a, ∃ j ≤ b, ∃ u v : Nat, possible qa a r i u ∧
      possible qb b s j v ∧ i*j+(u+v)+1=m

private theorem marked_side_bounds (q : Bool) (n r i u : Nat)
    (hu : if q then u = (if i=0 then 0 else 1)
      else u ≤ i ∧ u ≤ r ∧ i+r ≤ n+u) :
    sideLo q n r i ≤ u ∧ u ≤ sideHi q r i := by
  cases q <;> simp [sideLo, sideHi] at hu ⊢ <;> omega

theorem marked_parent_impossible (w : MarkedCase) (hw : markedEntry w = true) :
    ¬ ParentConstraint w.c w.m := by
  intro h
  unfold markedEntry at hw
  simp only [Bool.and_eq_true] at hw
  have raw : decide (0 < w.a ∧ 0 < w.b ∧ w.r ≤ w.a ∧ w.s ≤ w.b ∧
      w.c = w.a*w.b+(w.r+w.s)+1) = true := by tauto
  obtain ⟨ha, hb, hr, hs, hc⟩ := of_decide_eq_true raw
  have flagA : (!w.qa || decide (w.r = 1)) = true := by tauto
  have flagB : (!w.qb || decide (w.s = 1)) = true := by tauto
  have hqa : w.qa = true → w.r = 1 := by
    intro e
    simpa [e] using flagA
  have hqb : w.qb = true → w.s = 1 := by
    intro e
    simpa [e] using flagB
  have rows : (List.range (w.a+1)).all (fun i =>
      (List.range (w.b+1)).all fun j =>
        let lo := i*j + sideLo w.qa w.a w.r i + sideLo w.qb w.b w.s j + 1
        let hi := i*j + sideHi w.qa w.r i + sideHi w.qb w.s j + 1
        decide (w.m < lo ∨ hi < w.m)) = true := by tauto
  obtain ⟨i, hi, j, hj, u, v, hu, hv, eq⟩ :=
    h w.a w.b w.r w.s w.qa w.qb ha hb hr hs hc hqa hqb
  have imem : i ∈ List.range (w.a+1) := List.mem_range.mpr (by omega)
  have jmem : j ∈ List.range (w.b+1) := List.mem_range.mpr (by omega)
  have row := List.all_eq_true.mp rows i imem
  have outside := of_decide_eq_true (List.all_eq_true.mp row j jmem)
  have bu := marked_side_bounds w.qa w.a w.r i u hu
  have bv := marked_side_bounds w.qb w.b w.s j v hv
  omega

end OMA.EricksonBoundary

namespace Erickson.Homogeneous

open Finset

/-- A class can give no new color, one shared color, or one color per token. -/
inductive Mode where
  | off | shared | unique
deriving DecidableEq

def Mode.count : Mode → Nat → Nat
  | .off, _ => 0
  | .shared, n => if 0 < n then 1 else 0
  | .unique, n => n

def Mode.paint {A : Type*} : Mode → A → Option (Option A)
  | .off, _ => none
  | .shared, _ => some none
  | .unique, a => some (some a)

def Mode.support {A : Type*} [DecidableEq A] (m : Mode) (s : Finset A) :
    Finset (Option A) :=
  match m with
  | .off => ∅
  | .shared => if s.Nonempty then {none} else ∅
  | .unique => s.image some

theorem Mode.mem_support {A : Type*} [DecidableEq A] (m : Mode) (s : Finset A) (q : Option A) :
    q ∈ m.support s ↔ ∃ x ∈ s, m.paint x = some q := by
  cases m with
  | off => simp [Mode.support, Mode.paint]
  | unique => simp [Mode.support, Mode.paint, Finset.mem_image]
  | shared =>
    by_cases hs : s.Nonempty
    · obtain ⟨w, hw⟩ := hs
      simp only [Mode.support, Mode.paint, if_pos (show s.Nonempty from ⟨w, hw⟩), Finset.mem_singleton,
        Option.some.injEq]
      constructor
      · rintro rfl
        exact ⟨w, hw, rfl⟩
      · rintro ⟨_, _, h⟩
        exact h.symm
    · have hz : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      subst s
      simp [Mode.support, Mode.paint]

theorem Mode.card_support {A : Type*} [DecidableEq A] (m : Mode) (s : Finset A) :
    (m.support s).card = m.count s.card := by
  cases m with
  | off => simp [Mode.support, Mode.count]
  | unique =>
    change (s.image some).card = s.card
    exact Finset.card_image_of_injective _ (fun _ _ e => Option.some.inj e)
  | shared =>
    by_cases hs : s.Nonempty
    · simp [Mode.support, Mode.count, hs, Finset.card_pos.mpr hs]
    · have hz : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      subst s
      simp [Mode.support, Mode.count]

theorem pair_tokens {A : Type*} [DecidableEq A] {S w : Finset A} :
    w ∈ S.powersetCard 2 ↔ ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ ({i,j} : Finset A) = w := by
  rw [Finset.mem_powersetCard]
  constructor
  · rintro ⟨hs,hc⟩
    obtain ⟨i,j,hij,rfl⟩ := Finset.card_eq_two.mp hc
    exact ⟨i,hs (by simp),j,hs (by simp),hij,rfl⟩
  · rintro ⟨i,hi,j,hj,hij,rfl⟩
    refine ⟨?_, Finset.card_pair hij⟩
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hi
    · exact hj

structure Modes where
  leftEdges : Mode
  leftMarks : Mode
  rightEdges : Mode
  rightMarks : Mode
  cross : Mode

abbrev Raw (A B : Type*) :=
  (Finset A) ⊕ (A ⊕ ((Finset B) ⊕ (B ⊕ (A × B))))

abbrev Colored (A B : Type*) :=
  (Option (Finset A)) ⊕ ((Option A) ⊕ ((Option (Finset B)) ⊕ ((Option B) ⊕ Option (A × B))))

def rawPalette {A B : Type*} [DecidableEq A] [DecidableEq B] (S : Finset A) (T : Finset B) :
    Finset (Raw A B) :=
  (S.powersetCard 2).disjSum (S.disjSum ((T.powersetCard 2).disjSum (T.disjSum (S ×ˢ T))))

def palette {A B : Type*} [DecidableEq A] [DecidableEq B] (g : Modes) (S : Finset A) (T : Finset B) :
    Finset (Option (Colored A B)) :=
  ((g.leftEdges.support (S.powersetCard 2)).disjSum
    ((g.leftMarks.support S).disjSum ((g.rightEdges.support (T.powersetCard 2)).disjSum
      ((g.rightMarks.support T).disjSum (g.cross.support (S ×ˢ T)))))).insertNone

def Modes.mass (g : Modes) (a b : Nat) :=
  g.leftEdges.count (a.choose 2) + (g.leftMarks.count a +
    (g.rightEdges.count (b.choose 2) + (g.rightMarks.count b + g.cross.count (a*b)))) + 1

theorem palette_card {A B : Type*} [DecidableEq A] [DecidableEq B]
    (g : Modes) (S : Finset A) (T : Finset B) :
    (palette g S T).card = g.mass S.card T.card := by
  simp only [palette, Modes.mass, Finset.card_insertNone, Finset.card_disjSum,
    Mode.card_support, Finset.card_powersetCard, Finset.card_product]

end Erickson.Homogeneous

namespace Erickson.Homogeneous

open Finset

abbrev Vertex (A B : Type*) := Option (A ⊕ B)

def leftSet {A B : Type*} [Fintype A] [DecidableEq A] [DecidableEq B]
    (U : Finset (Vertex A B)) : Finset A := univ.filter fun i => some (.inl i) ∈ U

def rightSet {A B : Type*} [Fintype B] [DecidableEq A] [DecidableEq B]
    (U : Finset (Vertex A B)) : Finset B := univ.filter fun j => some (.inr j) ∈ U

def pattern {A B : Type*} [DecidableEq A] [DecidableEq B] :
    Vertex A B → Vertex A B → Option (Raw A B)
  | none,none => none
  | none,some (.inl i) | some (.inl i),none => some (.inr (.inl i))
  | none,some (.inr j) | some (.inr j),none => some (.inr (.inr (.inr (.inl j))))
  | some (.inl i),some (.inl j) => some (.inl {i,j})
  | some (.inr i),some (.inr j) => some (.inr (.inr (.inl {i,j})))
  | some (.inl i),some (.inr j) | some (.inr j),some (.inl i) =>
    some (.inr (.inr (.inr (.inr (i,j)))))

theorem pattern_symm {A B : Type*} [DecidableEq A] [DecidableEq B]
    (u v : Vertex A B) : pattern u v = pattern v u := by
  rcases u with _ | (i|j) <;> rcases v with _ | (k|l) <;> simp [pattern,Finset.pair_comm]

theorem raw_realized {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (U : Finset (Vertex A B)) (hu : none ∈ U) (w : Raw A B) :
    w ∈ rawPalette (leftSet U) (rightSet U) ↔
      ∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧ pattern x y = some w := by
  constructor
  · intro h
    rcases w with q | (i | (q | (j | ⟨i,j⟩)))
    · have hq : q ∈ (leftSet U).powersetCard 2 := by simpa [rawPalette] using h
      obtain ⟨i,hi,j,hj,hn,e⟩ := pair_tokens.mp hq
      exact ⟨some (.inl i),by simpa [leftSet] using hi,some (.inl j),by simpa [leftSet] using hj,
        by simpa using hn,congrArg (fun k => some (Sum.inl k)) e⟩
    · exact ⟨none,hu,some (.inl i),by simpa [rawPalette,leftSet] using h,by simp,rfl⟩
    · have hq : q ∈ (rightSet U).powersetCard 2 := by simpa [rawPalette] using h
      obtain ⟨i,hi,j,hj,hn,e⟩ := pair_tokens.mp hq
      exact ⟨some (.inr i),by simpa [rightSet] using hi,some (.inr j),by simpa [rightSet] using hj,
        by simpa using hn,congrArg (fun k => some (Sum.inr (Sum.inr (Sum.inl k)))) e⟩
    · exact ⟨none,hu,some (.inr j),by simpa [rawPalette,rightSet] using h,by simp,rfl⟩
    · have mem : some (.inl i : A ⊕ B) ∈ U ∧ some (.inr j : A ⊕ B) ∈ U := by
        simpa [rawPalette,leftSet,rightSet] using h
      exact ⟨_,mem.1,_,mem.2,by simp,rfl⟩
  · rintro ⟨x,hx,y,hy,hn,he⟩
    rcases x with _ | (i|j) <;> rcases y with _ | (k|l)
    · exact (hn rfl).elim
    · simp only [pattern, Option.some.injEq] at he
      subst w
      simpa [rawPalette,leftSet] using hy
    · simp only [pattern, Option.some.injEq] at he
      subst w
      simpa [rawPalette,rightSet] using hy
    · simp only [pattern, Option.some.injEq] at he
      subst w
      simpa [rawPalette,leftSet] using hx
    · simp only [pattern, Option.some.injEq] at he
      subst w
      simp only [rawPalette,inl_mem_disjSum,pair_tokens]
      exact ⟨i,by simpa [leftSet] using hx,k,by simpa [leftSet] using hy,by simpa using hn,rfl⟩
    · simp only [pattern, Option.some.injEq] at he
      subst w
      simp [rawPalette,leftSet,rightSet,hx,hy]
    · simp only [pattern, Option.some.injEq] at he
      subst w
      simpa [rawPalette,rightSet] using hx
    · simp only [pattern, Option.some.injEq] at he
      subst w
      simp [rawPalette,leftSet,rightSet,hx,hy]
    · simp only [pattern, Option.some.injEq] at he
      subst w
      simp only [rawPalette,inr_mem_disjSum,inl_mem_disjSum,pair_tokens]
      exact ⟨j,by simpa [rightSet] using hx,l,by simpa [rightSet] using hy,by simpa using hn,rfl⟩

def render {A B : Type*} (g : Modes) : Raw A B → Option (Colored A B)
  | .inl (x) => (g.leftEdges.paint x).map (fun z => .inl (z))
  | .inr (.inl (x)) => (g.leftMarks.paint x).map (fun z => .inr (.inl (z)))
  | .inr (.inr (.inl (x))) => (g.rightEdges.paint x).map (fun z => .inr (.inr (.inl (z))))
  | .inr (.inr (.inr (.inl (x)))) => (g.rightMarks.paint x).map (fun z => .inr (.inr (.inr (.inl (z)))))
  | .inr (.inr (.inr (.inr (x)))) => (g.cross.paint x).map (fun z => .inr (.inr (.inr (.inr (z)))))

theorem rendered_mem {A B : Type*} [DecidableEq A] [DecidableEq B]
    (g : Modes) (S : Finset A) (T : Finset B) (q : Colored A B) :
    some q ∈ palette g S T ↔ ∃ w ∈ rawPalette S T, render g w = some q := by
  constructor
  · intro h
    rcases q with z | (z | (z | (z | z)))
    · simp only [palette,some_mem_insertNone,inl_mem_disjSum,Mode.mem_support] at h
      obtain ⟨x,hx,he⟩ := h
      exact ⟨.inl (x),by simpa [rawPalette] using hx,by simp [render,he]⟩
    · simp only [palette,some_mem_insertNone,inl_mem_disjSum,inr_mem_disjSum,Mode.mem_support] at h
      obtain ⟨x,hx,he⟩ := h
      exact ⟨.inr (.inl (x)),by simpa [rawPalette] using hx,by simp [render,he]⟩
    · simp only [palette,some_mem_insertNone,inl_mem_disjSum,inr_mem_disjSum,Mode.mem_support] at h
      obtain ⟨x,hx,he⟩ := h
      exact ⟨.inr (.inr (.inl (x))),by simpa [rawPalette] using hx,by simp [render,he]⟩
    · simp only [palette,some_mem_insertNone,inl_mem_disjSum,inr_mem_disjSum,Mode.mem_support] at h
      obtain ⟨x,hx,he⟩ := h
      exact ⟨.inr (.inr (.inr (.inl (x)))),by simpa [rawPalette] using hx,by simp [render,he]⟩
    · simp only [palette,some_mem_insertNone,inr_mem_disjSum,Mode.mem_support] at h
      obtain ⟨x,hx,he⟩ := h
      exact ⟨.inr (.inr (.inr (.inr (x)))),by simpa [rawPalette] using hx,by simp [render,he]⟩
  · rintro ⟨w,hw,he⟩
    rcases w with x | (x | (x | (x | x)))
    · cases hx : g.leftEdges.paint x with
      | none => simp [render,hx] at he
      | some z =>
        simp only [render,hx,Option.map_some,Option.some.injEq] at he
        subst q
        simp only [palette,some_mem_insertNone,inl_mem_disjSum,Mode.mem_support]
        exact ⟨x,by simpa [rawPalette] using hw,hx⟩
    · cases hx : g.leftMarks.paint x with
      | none => simp [render,hx] at he
      | some z =>
        simp only [render,hx,Option.map_some,Option.some.injEq] at he
        subst q
        simp only [palette,some_mem_insertNone,inl_mem_disjSum,inr_mem_disjSum,Mode.mem_support]
        exact ⟨x,by simpa [rawPalette] using hw,hx⟩
    · cases hx : g.rightEdges.paint x with
      | none => simp [render,hx] at he
      | some z =>
        simp only [render,hx,Option.map_some,Option.some.injEq] at he
        subst q
        simp only [palette,some_mem_insertNone,inl_mem_disjSum,inr_mem_disjSum,Mode.mem_support]
        exact ⟨x,by simpa [rawPalette] using hw,hx⟩
    · cases hx : g.rightMarks.paint x with
      | none => simp [render,hx] at he
      | some z =>
        simp only [render,hx,Option.map_some,Option.some.injEq] at he
        subst q
        simp only [palette,some_mem_insertNone,inl_mem_disjSum,inr_mem_disjSum,Mode.mem_support]
        exact ⟨x,by simpa [rawPalette] using hw,hx⟩
    · cases hx : g.cross.paint x with
      | none => simp [render,hx] at he
      | some z =>
        simp only [render,hx,Option.map_some,Option.some.injEq] at he
        subst q
        simp only [palette,some_mem_insertNone,inr_mem_disjSum,Mode.mem_support]
        exact ⟨x,by simpa [rawPalette] using hw,hx⟩

def edge {A B : Type*} [DecidableEq A] [DecidableEq B]
    (g : Modes) (u v : Vertex A B) : Option (Colored A B) :=
  if u=v then none else (pattern u v).bind (render g)

theorem edge_symm {A B : Type*} [DecidableEq A] [DecidableEq B]
    (g : Modes) (u v : Vertex A B) : edge g u v = edge g v u := by
  by_cases h : u=v
  · subst v
    rfl
  · have hvu : v ≠ u := Ne.symm h
    simp only [edge,if_neg h,if_neg hvu]
    rw [pattern_symm u v]

def realized {V C : Type*} [DecidableEq V] [DecidableEq C]
    (edgeFn : V → V → C) (base : C) (U : Finset V) :=
  insert base (((U ×ˢ U).filter fun z => z.1 ≠ z.2).image (fun z => edgeFn z.1 z.2))

theorem mem_realized {V C : Type*} [DecidableEq V] [DecidableEq C]
    (edgeFn : V → V → C) (base q : C) (U : Finset V) :
    q ∈ realized edgeFn base U ↔ q=base ∨ ∃ u ∈ U, ∃ v ∈ U, u≠v ∧ edgeFn u v=q := by
  simp only [realized,mem_insert,mem_image,mem_filter,mem_product,Prod.exists]
  aesop

theorem exact_palette {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    [DecidableEq (Option (Colored A B))]
    (g : Modes) (U : Finset (Vertex A B)) (hu : none ∈ U) :
    realized (edge g) none U = palette g (leftSet U) (rightSet U) := by
  ext q
  cases q with
  | none => simp [realized,palette]
  | some q =>
    rw [mem_realized, rendered_mem]
    simp only [Option.some_ne_none,false_or]
    constructor
    · rintro ⟨u,hu',v,hv,hn,e⟩
      cases h : pattern u v with
      | none => simp [edge,hn,h] at e
      | some w =>
        exact ⟨w,(raw_realized U hu w).mpr ⟨u,hu',v,hv,hn,h⟩,by simpa [edge,hn,h] using e⟩
    · rintro ⟨w,hw,e⟩
      obtain ⟨u,hu',v,hv,hn,h⟩ := (raw_realized U hu w).mp hw
      exact ⟨u,hu',v,hv,hn,by simpa [edge,hn,h] using e⟩

theorem actual_palette_card {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    [DecidableEq (Option (Colored A B))]
    (g : Modes) (U : Finset (Vertex A B)) (hu : none ∈ U) :
    (realized (edge g) none U).card = g.mass (leftSet U).card (rightSet U).card := by
  rw [exact_palette g U hu,palette_card]

end Erickson.Homogeneous

namespace Erickson.Homogeneous

open Finset
open OMA.S_opg_exact_colorings_of_graphs
open OMA.R_opg_exact_colorings_of_graphs_R2
open OMA.R_opg_exact_colorings_of_graphs_R2_H1_R1

/-- Apply the public marked-graph transfer theorem to an actual five-slot
two-class palette. Colors are restricted to the palette of the full graph. -/
theorem homogeneous {a b c m : Nat} (g : Modes) (hn : a+b ≤ 2*c)
    (hc : g.mass a b = c)
    (ok : ∀ i : Fin (a+1), ∀ j : Fin (b+1), g.mass i.val j.val ≠ m) : ¬ P c m := by
  classical
  let W := Vertex (Fin a) (Fin b)
  let K : Finset (Option (Colored (Fin a) (Fin b))) := realized (edge g) none (univ : Finset W)
  have belongs (u v : W) : edge g u v ∈ K := by
    change edge g u v ∈ realized (edge g) none univ
    rw [mem_realized]
    by_cases eq : u=v
    · left
      simp [edge,eq]
    · exact Or.inr ⟨u,mem_univ _,v,mem_univ _,eq,rfl⟩
  let e (u v : W) : ↥K := ⟨edge g u v,belongs u v⟩
  have e_base : (e none none).val = none := by simp [e,edge]
  have lift_mem (U : Finset W) (q : ↥K) :
      q ∈ realized e (e none none) U ↔ q.val ∈ realized (edge g) none U := by
    rw [mem_realized,mem_realized]
    constructor
    · rintro (hq | ⟨u,hu,v,hv,ne,col⟩)
      · exact Or.inl ((congrArg (fun z : ↥K => z.val) hq).trans e_base)
      · exact Or.inr ⟨u,hu,v,hv,ne,congrArg (fun z : ↥K => z.val) col⟩
    · rintro (hq | ⟨u,hu,v,hv,ne,col⟩)
      · exact Or.inl (Subtype.ext (hq.trans e_base.symm))
      · exact Or.inr ⟨u,hu,v,hv,ne,Subtype.ext col⟩
  have incl (U : Finset W) : realized (edge g) none U ⊆ K := by
    intro q h
    rw [mem_realized] at h
    rcases h with rfl | ⟨u,_,v,_,_,rfl⟩
    · exact Finset.mem_insert_self _ _
    · exact belongs u v
  have im (U : Finset W) :
      (realized e (e none none) U).image Subtype.val = realized (edge g) none U := by
    ext q
    rw [mem_image]
    constructor
    · rintro ⟨q',hq,rfl⟩
      exact (lift_mem U q').mp hq
    · intro hq
      exact ⟨⟨q,incl U hq⟩,(lift_mem U ⟨q,incl U hq⟩).mpr hq,rfl⟩
  have whole : K.card = c := by
    change (realized (edge g) none (univ : Finset W)).card = c
    rw [actual_palette_card g _ (mem_univ none)]
    simpa [W,leftSet,rightSet] using hc
  have cardK : Fintype.card ↥K = c := by simpa using whole
  apply avoid_iff_finite.mpr
  apply transfer (V := Fin a ⊕ Fin b) (by simpa using hn) cardK e
    (fun u v => Subtype.ext (edge_symm g u v))
  change realized e (e none none) univ = univ ∧
    ∀ U : Finset W, none ∈ U → (realized e (e none none) U).card ≠ m
  constructor
  · ext q
    exact iff_of_true ((lift_mem univ q).mpr q.property) (mem_univ q)
  · intro U hu
    rw [← card_image_of_injective _ Subtype.val_injective, im, actual_palette_card g U hu]
    have hl : (leftSet U).card ≤ a := by simpa using (Finset.card_le_univ (leftSet U))
    have hr : (rightSet U).card ≤ b := by simpa using (Finset.card_le_univ (rightSet U))
    exact ok ⟨_,Nat.lt_succ_of_le hl⟩ ⟨_,Nat.lt_succ_of_le hr⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem case_11_6 : ¬ P 11 6 :=
  homogeneous (a := 2) (b := 2) ⟨.shared,.unique,.shared,.unique,.unique⟩
    (by decide) (by decide) (by decide)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem case_12_6 : ¬ P 12 6 :=
  homogeneous (a := 3) (b := 2) ⟨.shared,.unique,.off,.shared,.unique⟩
    (by decide) (by decide) (by decide)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem case_13_7 : ¬ P 13 7 :=
  homogeneous (a := 3) (b := 2) ⟨.unique,.off,.shared,.unique,.unique⟩
    (by decide) (by decide) (by decide)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem case_14_8 : ¬ P 14 8 :=
  homogeneous (a := 3) (b := 2) ⟨.shared,.unique,.shared,.unique,.unique⟩
    (by decide) (by decide) (by decide)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem case_20_10 : ¬ P 20 10 :=
  homogeneous (a := 3) (b := 3) ⟨.shared,.unique,.unique,.unique,.unique⟩
    (by decide) (by decide) (by decide)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem case_22_11 : ¬ P 22 11 :=
  homogeneous (a := 5) (b := 3) ⟨.off,.off,.unique,.unique,.unique⟩
    (by decide) (by decide) (by decide)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem case_23_12 : ¬ P 23 12 :=
  homogeneous (a := 4) (b := 3) ⟨.off,.unique,.unique,.unique,.unique⟩
    (by decide) (by decide) (by decide)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem case_24_12 : ¬ P 24 12 :=
  homogeneous (a := 4) (b := 3) ⟨.shared,.unique,.unique,.unique,.unique⟩
    (by decide) (by decide) (by decide)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem case_35_18 : ¬ P 35 18 :=
  homogeneous (a := 5) (b := 3) ⟨.unique,.unique,.shared,.unique,.unique⟩
    (by decide) (by decide) (by decide)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem case_48_24 : ¬ P 48 24 :=
  homogeneous (a := 6) (b := 4) ⟨.unique,.unique,.shared,.shared,.unique⟩
    (by decide) (by decide) (by decide)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem case_60_30 : ¬ P 60 30 :=
  homogeneous (a := 6) (b := 6) ⟨.shared,.shared,.unique,.unique,.unique⟩
    (by decide) (by decide) (by decide)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem case_61_31 : ¬ P 61 31 :=
  homogeneous (a := 11) (b := 2) ⟨.unique,.shared,.shared,.unique,.shared⟩
    (by decide) (by decide) (by decide)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem case_74_38 : ¬ P 74 38 :=
  homogeneous (a := 6) (b := 6) ⟨.unique,.shared,.unique,.unique,.unique⟩
    (by decide) (by decide) (by decide)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem case_109_55 : ¬ P 109 55 :=
  homogeneous (a := 12) (b := 3) ⟨.unique,.off,.unique,.unique,.unique⟩
    (by decide) (by decide) (by decide)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem case_110_56 : ¬ P 110 56 :=
  homogeneous (a := 12) (b := 3) ⟨.unique,.shared,.unique,.unique,.unique⟩
    (by decide) (by decide) (by decide)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem case_168_84 : ¬ P 168 84 :=
  homogeneous (a := 13) (b := 5) ⟨.unique,.unique,.unique,.shared,.unique⟩
    (by decide) (by decide) (by decide)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem case_180_90 : ¬ P 180 90 :=
  homogeneous (a := 11) (b := 8) ⟨.unique,.off,.unique,.unique,.unique⟩
    (by decide) (by decide) (by decide)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem case_181_91 : ¬ P 181 91 :=
  homogeneous (a := 10) (b := 9) ⟨.unique,.off,.unique,.unique,.unique⟩
    (by decide) (by decide) (by decide)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem case_420_210 : ¬ P 420 210 :=
  homogeneous (a := 16) (b := 13) ⟨.unique,.off,.unique,.unique,.unique⟩
    (by decide) (by decide) (by decide)

end Erickson.Homogeneous

namespace Erickson.Homogeneous

/-- An elimination rule for the nineteen stored rows, in their actual order. -/
theorem table_of_explicit (Q : Nat → Nat → Prop)
    (h11 : Q 11 6)
    (h12 : Q 12 6)
    (h13 : Q 13 7)
    (h14 : Q 14 8)
    (h20 : Q 20 10)
    (h22 : Q 22 11)
    (h23 : Q 23 12)
    (h24 : Q 24 12)
    (h35 : Q 35 18)
    (h48 : Q 48 24)
    (h60 : Q 60 30)
    (h61 : Q 61 31)
    (h74 : Q 74 38)
    (h109 : Q 109 55)
    (h110 : Q 110 56)
    (h168 : Q 168 84)
    (h180 : Q 180 90)
    (h181 : Q 181 91)
    (h420 : Q 420 210) :
    ∀ j : Fin 19, let w := OMA.EricksonBoundary.homogeneousCases[j.val]!
      Q w.c w.m := by
  refine Fin.cases h11 ?_
  refine Fin.cases h12 ?_
  refine Fin.cases h13 ?_
  refine Fin.cases h14 ?_
  refine Fin.cases h20 ?_
  refine Fin.cases h22 ?_
  refine Fin.cases h23 ?_
  refine Fin.cases h24 ?_
  refine Fin.cases h35 ?_
  refine Fin.cases h48 ?_
  refine Fin.cases h60 ?_
  refine Fin.cases h61 ?_
  refine Fin.cases h74 ?_
  refine Fin.cases h109 ?_
  refine Fin.cases h110 ?_
  refine Fin.cases h168 ?_
  refine Fin.cases h180 ?_
  refine Fin.cases h181 ?_
  refine Fin.cases h420 ?_
  exact fun j => j.elim0

end Erickson.Homogeneous

namespace Erickson.Homogeneous

/-- Each of the nineteen rows in the finite boundary proof has its own
actual marked graph with the listed forbidden number of colors. -/
theorem table_avoids : ∀ j : Fin 19,
    let w := OMA.EricksonBoundary.homogeneousCases[j.val]!
    ¬ OMA.S_opg_exact_colorings_of_graphs.P w.c w.m :=
  table_of_explicit (fun c m => ¬ OMA.S_opg_exact_colorings_of_graphs.P c m)
    case_11_6
    case_12_6
    case_13_7
    case_14_8
    case_20_10
    case_22_11
    case_23_12
    case_24_12
    case_35_18
    case_48_24
    case_60_30
    case_61_31
    case_74_38
    case_109_55
    case_110_56
    case_168_84
    case_180_90
    case_181_91
    case_420_210

end Erickson.Homogeneous

namespace OMA.EricksonBoundary

/-- The small-case computation returns an actual triangle, an excluded marked
rectangle, or a member of the nineteen explicitly realized homogeneous cases. -/
def FiniteOutcome (c m : Nat) : Prop :=
  TriangleGoal c m ∨ ¬ ParentConstraint c m ∨
    ∃ j : Fin 19, let w := homogeneousCases[j.val]!
      (w.c,w.m) = (c,m)

private theorem finite_exception_outcome {c m : Nat}
    (hm : (c,m) ∈ finiteExceptions) : FiniteOutcome c m := by
  obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp hm
  have len : finiteExceptions.length = 70 := by decide
  have he : finiteExceptions[j]! = (c,m) := by
    rw [getElem!_pos finiteExceptions j hj]
    exact eq
  rcases residual_coverage ⟨j,by omega⟩ with marked | other
  · obtain ⟨i,hi⟩ := marked
    have ident := hi.trans he
    have hc : (markedCases[i.val]!).c = c := congrArg Prod.fst ident
    have hcm : (markedCases[i.val]!).m = m := congrArg Prod.snd ident
    apply Or.inr ∘ Or.inl
    rw [← hc, ← hcm]
    exact marked_parent_impossible _ (marked_cases_checked i)
  · obtain ⟨i,hi⟩ := other
    exact Or.inr (Or.inr ⟨i,hi.trans he⟩)

private theorem row_outcome {p s k u code : Nat}
    (u3 : u < 3) (miss : ¬p ∣ s*k) (large : 10 < 2*(s*k)+u)
    (three : 3 ≤ s*k+u) (row : finiteRow p s (3*k+u) code = true) :
    FiniteOutcome (2*(s*k)+u) (s*k+u) := by
  have div3 : (3*k+u)/3 = k := by omega
  have mod3 : (3*k+u)%3 = u := by omega
  have nmod : ¬s*k%p = 0 := fun h => miss (Nat.dvd_of_mod_eq_zero h)
  simp only [finiteRow,div3,mod3,Bool.or_eq_true,Bool.and_eq_true,
    decide_eq_true_eq,List.contains_iff_mem] at row
  rcases row with ((((h|h)|h)|h)|h)
  · exact (nmod h).elim
  · omega
  · omega
  · exact Or.inl (finite_gives_triangle h.2)
  · exact finite_exception_outcome h

/-- The first gap outside the finite table for the least missing odd prime. -/
def smallCut : Nat → Nat
  | 3 => 180
  | 5 => 1300
  | 7 => 6468
  | 11 => 39204
  | 13 => 130468
  | 17 => 519044
  | 19 => 1480100
  | 23 => 4877380
  | _ => 0

theorem small_table_outcome {g p c m u : Nat}
    (least : LeastMissing g p) (p29 : p < 29) (below : g < smallCut p)
    (u3 : u < 3) (hc : c = 2*g+u) (hm : m = g+u)
    (large : 10 < c) (three : 3 ≤ m) : FiniteOutcome c m := by
  subst c
  subst m
  have miss := least.2.2.1
  have prior := least.2.2.2
  have stride5 (hp : 3 < p) : 3 ∣ g := by
    have curr := prior 3 hp (by decide) (by decide)
    exact curr
  have stride7 (hp : 5 < p) : 15 ∣ g := by
    have curr := prior 5 hp (by decide) (by decide)
    exact (show Nat.Coprime 3 5 by decide).mul_dvd_of_dvd_of_dvd (stride5 (by omega)) curr
  have stride11 (hp : 7 < p) : 105 ∣ g := by
    have curr := prior 7 hp (by decide) (by decide)
    exact (show Nat.Coprime 15 7 by decide).mul_dvd_of_dvd_of_dvd (stride7 (by omega)) curr
  have stride13 (hp : 11 < p) : 1155 ∣ g := by
    have curr := prior 11 hp (by decide) (by decide)
    exact (show Nat.Coprime 105 11 by decide).mul_dvd_of_dvd_of_dvd (stride11 (by omega)) curr
  have stride17 (hp : 13 < p) : 15015 ∣ g := by
    have curr := prior 13 hp (by decide) (by decide)
    exact (show Nat.Coprime 1155 13 by decide).mul_dvd_of_dvd_of_dvd (stride13 (by omega)) curr
  have stride19 (hp : 17 < p) : 255255 ∣ g := by
    have curr := prior 17 hp (by decide) (by decide)
    exact (show Nat.Coprime 15015 17 by decide).mul_dvd_of_dvd_of_dvd (stride17 (by omega)) curr
  have stride23 (hp : 19 < p) : 4849845 ∣ g := by
    have curr := prior 19 hp (by decide) (by decide)
    exact (show Nat.Coprime 255255 19 by decide).mul_dvd_of_dvd_of_dvd (stride19 (by omega)) curr
  rcases small_missing least p29 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · let k := g
    have eq : g = 1*k := (Nat.one_mul _).symm
    rw [eq] at miss large three ⊢
    have cap : g < 180 := below
    change k < 180 at cap
    exact row_outcome u3 miss large three (small_prime_3 ⟨3*k+u,by omega⟩)
  · obtain ⟨k,rfl⟩ := stride5 (by decide)
    have cap : 3*k < 1300 := below
    exact row_outcome u3 miss large three (small_prime_5 ⟨3*k+u,by omega⟩)
  · obtain ⟨k,rfl⟩ := stride7 (by decide)
    have cap : 15*k < 6468 := below
    exact row_outcome u3 miss large three (small_prime_7 ⟨3*k+u,by omega⟩)
  · obtain ⟨k,rfl⟩ := stride11 (by decide)
    have cap : 105*k < 39204 := below
    exact row_outcome u3 miss large three (small_prime_11 ⟨3*k+u,by omega⟩)
  · obtain ⟨k,rfl⟩ := stride13 (by decide)
    have cap : 1155*k < 130468 := below
    exact row_outcome u3 miss large three (small_prime_13 ⟨3*k+u,by omega⟩)
  · obtain ⟨k,rfl⟩ := stride17 (by decide)
    have cap : 15015*k < 519044 := below
    exact row_outcome u3 miss large three (small_prime_17 ⟨3*k+u,by omega⟩)
  · obtain ⟨k,rfl⟩ := stride19 (by decide)
    have cap : 255255*k < 1480100 := below
    exact row_outcome u3 miss large three (small_prime_19 ⟨3*k+u,by omega⟩)
  · obtain ⟨k,rfl⟩ := stride23 (by decide)
    have cap : 4849845*k < 4877380 := below
    exact row_outcome u3 miss large three (small_prime_23 ⟨3*k+u,by omega⟩)

theorem finite_boundary {g p N c m : Nat} (least : LeastMissing g p)
    (cases : (p=3 ∧ N=4) ∨ (p=5 ∧ N=12) ∨ (p=7 ∧ N=32) ∨
      (p=11 ∧ N=80) ∨ (p=13 ∧ N=192) ∨ (p=17 ∧ N=448) ∨
      (p=19 ∧ N=1024) ∨ (p=23 ∧ N=2304))
    (small : g < 4*p^2*(N+1)) (hc : 10 < c) (hm : 3 ≤ m) (cg : c=m+g)
    (lower : c ≤ 2*m) (upper : 2*m ≤ c+2) (parent : ParentConstraint c m) :
    TriangleGoal c m ∨ ¬ OMA.S_opg_exact_colorings_of_graphs.P c m := by
  have hp : p < 29 ∧ 4*p^2*(N+1) = smallCut p := by
    rcases cases with h|h|h|h|h|h|h|h <;> obtain ⟨rfl,rfl⟩ := h <;> decide
  rw [hp.2] at small
  let u := 2*m-c
  have hu : u < 3 := by dsimp [u]; omega
  have ec : c=2*g+u := by dsimp [u]; omega
  have em : m=g+u := by dsimp [u]; omega
  rcases small_table_outcome least hp.1 small hu ec em hc hm with t|impossible|exceptional
  · exact Or.inl t
  · exact (impossible parent).elim
  · obtain ⟨i,h⟩ := exceptional
    have h1 : (homogeneousCases[i.val]!).c = c := congrArg Prod.fst h
    have h2 : (homogeneousCases[i.val]!).m = m := congrArg Prod.snd h
    apply Or.inr
    rw [← h1, ← h2]
    exact Erickson.Homogeneous.table_avoids i

end OMA.EricksonBoundary

namespace OMA.EricksonBoundary

private theorem triangle_refutes {c m : Nat} (goal : TriangleGoal c m) :
    ¬ OMA.S_opg_exact_colorings_of_graphs.P c m := by
  obtain ⟨p,L,e,d,hp,odd,hd,hc,left,right,reject⟩ := goal
  exact Erickson.TriangleDirections.avoid_by_triangles hp odd hd hc left right reject

private theorem small_configuration {g p : Nat} (least : LeastMissing g p)
    (small : p < 29) : ∃ (N : Nat) (_ : SieveParameters p N),
      (p=3 ∧ N=4) ∨ (p=5 ∧ N=12) ∨ (p=7 ∧ N=32) ∨ (p=11 ∧ N=80) ∨ (p=13 ∧ N=192) ∨ (p=17 ∧ N=448) ∨ (p=19 ∧ N=1024) ∨ (p=23 ∧ N=2304) := by
  rcases small_missing least small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨4,configuration3,by decide⟩
  · exact ⟨12,configuration5,by decide⟩
  · exact ⟨32,configuration7,by decide⟩
  · exact ⟨80,configuration11,by decide⟩
  · exact ⟨192,configuration13,by decide⟩
  · exact ⟨448,configuration17,by decide⟩
  · exact ⟨1024,configuration19,by decide⟩
  · exact ⟨2304,configuration23,by decide⟩

/-- The marked bipartite necessary condition and our explicit palette
witnesses eliminate every pair on the three boundary lines. -/
theorem boundary_lines : OMA.R_opg_exact_colorings_of_graphs_R2_H1_R1.H1 := by
  intro c m hc hm below near upper parent
  let g := c-m
  have hg : 0 < g := by dsimp [g]; omega
  have cg : c=m+g := by dsimp [g]; omega
  have twice : 2*g ≤ c := by dsimp [g]; omega
  have gm : g ≤ m := by dsimp [g]; omega
  obtain ⟨p,least⟩ := exists_least_missing g hg
  by_cases large_prime : 29 ≤ p
  · obtain ⟨N,cfg,threshold⟩ := large_configuration hg least large_prime
    exact triangle_refutes (triangle_of_sieve least cfg threshold cg twice near gm)
  obtain ⟨N,cfg,cases⟩ := small_configuration least (by omega)
  by_cases threshold : 4*p^2*(N+1) ≤ g
  · exact triangle_refutes (triangle_of_sieve least cfg threshold cg twice near gm)
  exact (finite_boundary least cases (by omega) hc hm cg near upper parent).elim
    triangle_refutes id

end OMA.EricksonBoundary

theorem OMA.solution : OMA.R_opg_exact_colorings_of_graphs_R2_H1_R1.H1 :=
  OMA.EricksonBoundary.boundary_lines
