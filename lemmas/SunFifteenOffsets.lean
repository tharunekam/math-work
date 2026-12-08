import SunSevenObstructions
import SunFifteenAvoidance

/-! Fixed-input obstructions across fifteen consecutive odd second roots. -/
namespace SunFifteenOffsets
open SunRayInert

def firstSquare (n : Nat) : Nat := if n%3=2 then 9 else 1
def residual (n i : Nat) : Nat := n-(firstSquare n+25^i)
def hits (n p i : Nat) : Bool := decide (p∣residual n i)
def exceptional (p : Nat) : Bool := decide (p=7 ∨ p=31)

private theorem chosen (n : Nat) :
    (firstSquare n=9 ∧ n%3=2) ∨ (firstSquare n=1 ∧ n%3≠2) := by
  by_cases h : n%3=2 <;> simp [firstSquare,h]

/-- All fifteen residuals are genuinely nonnegative, 5 mod 8 and prime to 3. -/
theorem residual_facts {n i : Nat} (hn : n%8=7) (large : 9+25^14≤n) (hi : i<15) :
    n=firstSquare n+25^i+residual n i ∧ residual n i%8=5 ∧ ¬3∣residual n i := by
  have le := Nat.pow_le_pow_right (by decide : 0<25) (show i≤14 by omega)
  have p3 : 25^i%3=1 := by rw [Nat.pow_mod]; simp
  have p8 : 25^i%8=1 := by rw [Nat.pow_mod]; simp
  have ch := chosen n
  unfold residual
  omega

private theorem unit_of_prime {p m : Nat} (hp : PrimeByDivisors p) (h : ¬p∣m) :
    p.Coprime m := by
  rcases hp.2 (p.gcd m) (Nat.gcd_dvd_left p m) with e|e
  · exact e
  · exact False.elim (h (e ▸ Nat.gcd_dvd_right p m))

/-- A common odd multiple of 25^k-1 for k=1,2,3,4,6 after including its
2-part. Its only inert prime divisors are 3,7 and 31. -/
private def K : Nat := 152832030624

private theorem ordinary_unit {p : Nat} (prime : PrimeByDivisors p) (inert : p%4=3)
    (h3 : p≠3) (h7 : p≠7) (h31 : p≠31) (i : Nat) : p.Coprime (25^i*K) := by
  have small (z : Nat) (mem : z∈[2,3,5,7,13,31,313,601]) : p.Coprime z := by
    apply unit_of_prime prime
    intro div
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    have bound := Nat.le_of_dvd (by omega : 0<z) div
    have table : ∀ q : Fin 602, q.val%4=3 → q.val≠3 → q.val≠7 → q.val≠31 →
        ¬(q.val∣2 ∨ q.val∣3 ∨ q.val∣5 ∨ q.val∣7 ∨ q.val∣13 ∨ q.val∣31 ∨ q.val∣313 ∨ q.val∣601) := by
      decide +kernel
    apply table ⟨p,by omega⟩ inert h3 h7 h31
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp_all
  have u2 := small 2 (by decide)
  have u3 := small 3 (by decide)
  have u5 := small 5 (by decide)
  have u7 := small 7 (by decide)
  have u13 := small 13 (by decide)
  have u31 := small 31 (by decide)
  have u313 := small 313 (by decide)
  have u601 := small 601 (by decide)
  have u25 : p.Coprime 25 := u5.pow_right 2
  have uk : p.Coprime K :=
    ((((((u2.pow_right 5).mul_right (u3.pow_right 2)).mul_right u7).mul_right u13).mul_right u31).mul_right u313).mul_right u601
  exact (u25.pow_right i).mul_right uk

private theorem small_gap {n p i j : Nat} (prime : PrimeByDivisors p) (inert : p%4=3)
    (ordinary : p≠3 ∧ p≠7 ∧ p≠31) (hn : n%8=7) (large : 9+25^14≤n)
    (ij : i<j) (hj : j<15) (gap : j-i<5 ∨ j-i=6)
    (h₁ : p∣residual n i) (h₂ : p∣residual n j) : False := by
  have ei := (residual_facts hn large (Nat.lt_trans ij hj)).1
  have ej := (residual_facts hn large hj).1
  let k := j-i
  have ik : i+k=j := by dsimp [k]; omega
  have power : 25^j=25^i*25^k := by rw [← Nat.pow_add,ik]
  have pos : 1≤25^k := Nat.pow_pos (by decide)
  have delta : residual n i-residual n j = 25^i*(25^k-1) := by
    rw [Nat.mul_sub,Nat.mul_one,← power]
    omega
  have div := Nat.dvd_sub h₁ h₂
  rw [delta] at div
  have finite : ∀ v : Fin 7, 0<v.val → (v.val<5 ∨ v.val=6) → 25^v.val-1∣K := by decide +kernel
  have kdiv := finite ⟨k,by dsimp [k]; omega⟩ (by dsimp [k]; omega) gap
  have no := ordinary_unit prime inert ordinary.1 ordinary.2.1 ordinary.2.2 i
  have forbidden := Nat.dvd_trans div (Nat.mul_dvd_mul_left (25^i) kdiv)
  have one : p∣1 := no.dvd_of_dvd_mul_left (by simpa using forbidden)
  have bound := Nat.le_of_dvd (by decide : 0<1) one
  have high := prime.1
  omega

/-- Every ordinary inert prime has hits five or more positions apart, and no
two hits six positions apart. The permanently absent prime 3 also qualifies. -/
theorem separation {n p : Nat} (prime : PrimeByDivisors p) (inert : p%4=3)
    (ordinary : exceptional p=false) (hn : n%8=7) (large : 9+25^14≤n)
    (i j : Nat) (ij : i<j) (hj : j<15) (hiHit : hits n p i=true) (hjHit : hits n p j=true) :
    5≤j-i ∧ j-i≠6 := by
  have hiDiv := of_decide_eq_true hiHit
  have hjDiv := of_decide_eq_true hjHit
  have ne3 : p≠3 := fun e => (residual_facts hn large hj).2.2 (e ▸ hjDiv)
  have ne : p≠7 ∧ p≠31 := by simpa [exceptional] using ordinary
  have no (gap : j-i<5 ∨ j-i=6) := small_gap prime inert ⟨ne3,ne⟩ hn large ij hj gap hiDiv hjDiv
  constructor
  · by_cases bad : j-i<5
    · exact False.elim (no (Or.inl bad))
    · omega
  · exact fun e => no (Or.inr e)

/-- For 7 and 31 each hit has a single index class modulo 3. -/
theorem exception_class {n p : Nat} (ex : exceptional p=true) (hn : n%8=7)
    (large : 9+25^14≤n) :
    ∃ a<3, ∀ i, i<15 → hits n p i=true → i%3=a := by
  by_cases yes : ∃ i, i<15 ∧ hits n p i=true
  · obtain ⟨j,hj,jHit⟩ := yes
    refine ⟨j%3,Nat.mod_lt _ (by decide),?_⟩
    intro i hi iHit
    have eqn (k) (hk : k<15) (hit : hits n p k=true) : (n-firstSquare n)%p = 25^k%p := by
      have pos := (residual_facts hn large hk).1
      have raw := Nat.mod_eq_zero_of_dvd (of_decide_eq_true hit : p ∣ residual n k)
      have arranged : n=firstSquare n+(25^k+residual n k) := by simpa [Nat.add_assoc] using pos
      have diff := (congrArg (fun z => z-firstSquare n) arranged).trans (Nat.add_sub_cancel_left _ _)
      rw [diff, Nat.add_mod, raw]
      simp
    have same := (eqn i hi iHit).symm.trans (eqn j hj jHit)
    have pe : p=7 ∨ p=31 := of_decide_eq_true ex
    have tbl : ∀ x y : Fin 15, 25^x.val%p=25^y.val%p → x.val%3=y.val%3 := by
      rcases pe with rfl|rfl <;> decide +kernel
    exact tbl ⟨i,hi⟩ ⟨j,hj⟩ same
  · exact ⟨0,by decide,fun i hi hit => False.elim (yes ⟨i,hi,hit⟩)⟩

private theorem few_exceptional (ps : List Nat) (nd : ps.Nodup) : (ps.filter exceptional).length≤2 := by
  have short : (ps.filter exceptional).length≤([7,31] : List Nat).length := by
    apply (List.filter_sublist.nodup nd).length_le_of_subset
    intro p mem
    have hp : p=7 ∨ p=31 := of_decide_eq_true (List.mem_filter.mp mem).2
    simpa using hp
  exact short

/-- Every set of at most four inert primes misses one full admissible residual. -/
theorem avoid_four {n : Nat} (hn : n%8=7) (large : 9+25^14≤n)
    (ps : List Nat) (nd : ps.Nodup) (size : ps.length≤4)
    (primes : ∀ p∈ps, PrimeByDivisors p ∧ p%4=3) :
    ∃ i<15, ∀ p∈ps, ¬p∣residual n i := by
  obtain ⟨i,hi,clear⟩ := SunFifteenAvoidance.avoid ps exceptional (hits n) size
    (few_exceptional ps nd) (fun _ _ h => exception_class h hn large)
    (fun p mem h => separation (primes p mem).1 (primes p mem).2 h hn large)
  exact ⟨i,hi,fun p mem h => by
    have no := clear p mem
    change decide (p∣residual n i)=false at no
    simp [h] at no⟩

/-- If every residual has two factors in a supplied set of inert primes, the
set contains at least nine primes. -/
theorem nine_if_two_hits {n : Nat} (hn : n%8=7) (large : 9+25^14≤n)
    (ps : List Nat) (nd : ps.Nodup) (primes : ∀ p∈ps, PrimeByDivisors p ∧ p%4=3)
    (two : ∀ i<15, 2≤(ps.filter (fun p=>hits n p i)).length) : 9≤ps.length :=
  SunFifteenAvoidance.nine_labels ps exceptional (hits n) (few_exceptional ps nd)
    (fun _ _ h => exception_class h hn large)
    (fun p mem h => separation (primes p mem).1 (primes p mem).2 h hn large) two

private def distinctList : List Nat → List Nat
  | [] => []
  | p::ps => let tail := distinctList ps; if p∈tail then tail else p::tail

private theorem distinct_spec (xs : List Nat) :
    (distinctList xs).Nodup ∧ ∀ p, p∈distinctList xs ↔ p∈xs := by
  induction xs with
  | nil => simp [distinctList]
  | cons x xs ih =>
    rcases ih with ⟨nd,mem⟩
    by_cases seen : x∈distinctList xs
    · simp only [distinctList,if_pos seen]
      refine ⟨nd,?_⟩
      intro p
      rw [List.mem_cons,mem]
      constructor
      · exact Or.inr
      · rintro (rfl|hp)
        · exact (mem _).mp seen
        · exact hp
    · simp only [distinctList,if_neg seen]
      refine ⟨List.pairwise_cons.mpr ⟨?_,nd⟩,?_⟩
      · rintro _ h rfl; exact seen h
      · intro p; simp only [List.mem_cons,mem]

private theorem bad_factor {p r : Nat} (h : SunInertCompanion.Obstructs p r) : InertFactor p r := by
  obtain ⟨prime,hp,k,u,form,_⟩ := h
  refine ⟨prime,hp,?_⟩
  rw [form,Nat.pow_succ]
  exact Nat.dvd_trans (Nat.dvd_mul_left p _) (Nat.dvd_mul_right ..)

/-- At each sufficiently large seven-mod-eight input, either one of these
fifteen residuals passes the two-square criterion or nine distinct primes
of actual odd inert valuation occur among them. -/
theorem nine_prime_alternative {n : Nat} (hn : n%8=7) (large : 9+25^14≤n) :
    (∃ i<15, Clear (residual n i)) ∨
    ∃ ps : List Nat, ps.Nodup ∧ 9≤ps.length ∧
      ∀ p∈ps, ∃ i<15, SunInertCompanion.Obstructs p (residual n i) := by
  classical
  by_cases yes : ∃ i<15, Clear (residual n i)
  · exact Or.inl yes
  right
  have pairs (i : Fin 15) : ∃ w : Nat × Nat, w.1≠w.2 ∧
      SunInertCompanion.Obstructs w.1 (residual n i.val) ∧
      SunInertCompanion.Obstructs w.2 (residual n i.val) := by
    have fail : ¬Clear (residual n i.val) := fun h => yes ⟨i.val,i.isLt,h⟩
    obtain ⟨p,hp⟩ := SunSevenObstructions.not_clear_iff.mp fail
    have h8 := (residual_facts hn large i.isLt).2.1
    obtain ⟨q,ne,hq,_⟩ := SunInertCompanion.companion (by omega) hp
    exact ⟨(p,q),Ne.symm ne,hp,hq⟩
  let w := fun i : Fin 15 => Classical.choose (pairs i)
  have cert (i : Fin 15) := Classical.choose_spec (pairs i)
  change ∀ i : Fin 15, (w i).1≠(w i).2 ∧ _ at cert
  let row := fun i : Fin 15 => [(w i).1,(w i).2]
  let allP := (List.finRange 15).flatMap row
  let ps := distinctList allP
  have nd : ps.Nodup := (distinct_spec allP).1
  have inps (p) : p∈ps ↔ p∈allP := (distinct_spec allP).2 p
  have support (p) (h : p∈ps) : ∃ i<15, SunInertCompanion.Obstructs p (residual n i) := by
    obtain ⟨i,_,mem⟩ := List.mem_flatMap.mp ((inps _).mp h)
    refine ⟨i.val,i.isLt,?_⟩
    simp only [row,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact (cert i).2.1
    · exact (cert i).2.2
  refine ⟨ps,nd,nine_if_two_hits hn large ps nd (fun p h => ?_) (fun i hi => ?_),support⟩
  · obtain ⟨i,_,hp⟩ := support p h
    exact ⟨hp.1,hp.2.1⟩
  · let t : Fin 15 := ⟨i,hi⟩
    have both : (row t).Nodup := by simpa [row] using (cert t).1
    apply both.length_le_of_subset
    intro p h
    have inList := (inps p).mpr (List.mem_flatMap.mpr ⟨t,List.mem_finRange t,h⟩)
    refine List.mem_filter.mpr ⟨inList,?_⟩
    apply decide_eq_true
    simp only [row,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · exact (bad_factor (cert t).2.1).2.2
    · exact (bad_factor (cert t).2.2).2.2

end SunFifteenOffsets
