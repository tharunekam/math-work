import supplier_candidates

namespace SupplierSupport

def Prime (p : Nat) : Prop := 1<p ∧ ∀ d, 1<d → d<p → p%d ≠ 0

private theorem has_prime (n : Nat) (hn : 1<n) : ∃ q, Prime q ∧ q∣n := by
  classical
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hp : Prime n
    · exact ⟨n,hp,Nat.dvd_refl n⟩
    · obtain ⟨d,hd1,hdn,hd0⟩ : ∃ d, 1<d ∧ d<n ∧ n%d=0 := by
        apply Decidable.byContradiction
        intro no
        apply hp
        refine ⟨hn,fun d hd hlt eq => no ⟨d,hd,hlt,eq⟩⟩
      obtain ⟨q,hq,hd⟩ := ih d hdn hd1
      exact ⟨q,hq,Nat.dvd_trans hd (Nat.dvd_of_mod_eq_zero hd0)⟩

def Allowed (q : Nat) : Prop := q=2 ∨ q=41 ∨ q=1303 ∨ q=3301 ∨ q=3361

private theorem pure_anchor (k : Nat) (hk : 1<k) (small : k<36258)
    (h2 : ¬2∣k) (h41 : ¬41∣k) (support : ∀ q, Prime q → q∣k → Allowed q) :
    ∃ j : Fin 8, k=Supplier8191.anchors j := by
  obtain ⟨q,hq,qd⟩ := has_prime k hk
  have big (s : Nat) (hs : Prime s) (hd : s∣k) : s=1303 ∨ s=3301 ∨ s=3361 := by
    rcases support s hs hd with eq|eq|eq|eq|eq
    · exact (h2 (eq ▸ hd)).elim
    · exact (h41 (eq ▸ hd)).elim
    all_goals omega
  have qb := big q hq qd
  obtain ⟨t,eq⟩ := qd
  have tone : t=1 := by
    by_cases tt : 1<t
    · obtain ⟨s,hs,st⟩ := has_prime t tt
      have td : t∣k := eq ▸ Nat.dvd_mul_left .. 
      have sb := big s hs (Nat.dvd_trans st td)
      have sx := Nat.le_of_dvd (by omega : 0<t) st
      have large : 1303*1303 ≤ q*t := Nat.mul_le_mul (by omega) (by omega)
      omega
    · by_cases t0 : t=0
      · simp [t0] at eq; omega
      · omega
  rw [tone,Nat.mul_one] at eq
  rcases qb with h|h|h
  · exact ⟨1,eq.trans h⟩
  · exact ⟨2,eq.trans h⟩
  · exact ⟨3,eq.trans h⟩

private theorem smooth (k : Nat) (hk : 0<k) (small : k<36258)
    (support : ∀ q, Prime q → q∣k → Allowed q) :
    ∃ (j : Fin 8) (b c : Nat), k=2^b*41^c*Supplier8191.anchors j := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases h2 : 2∣k
    · obtain ⟨t,eq⟩ := h2
      have ht : 0<t ∧ t<k := by omega
      obtain ⟨j,b,c,h⟩ := ih t ht.2 ht.1 (by omega) (by
        intro q hp hd
        exact support _ hp (Nat.dvd_trans hd (eq ▸ Nat.dvd_mul_left ..)))
      refine ⟨j,b+1,c,?_⟩
      rw [eq,h,Nat.pow_succ]; ac_rfl
    by_cases h41 : 41∣k
    · obtain ⟨t,eq⟩ := h41
      have ht : 0<t ∧ t<k := by omega
      obtain ⟨j,b,c,h⟩ := ih t ht.2 ht.1 (by omega) (by
        intro q hp hd
        exact support _ hp (Nat.dvd_trans hd (eq ▸ Nat.dvd_mul_left ..)))
      refine ⟨j,b,c+1,?_⟩
      rw [eq,h,Nat.pow_succ]; ac_rfl
    by_cases h1 : k=1
    · exact ⟨0,0,0,h1⟩
    obtain ⟨j,eq⟩ := pure_anchor k (by omega) small h2 h41 support
    exact ⟨j,0,0,by simpa using eq⟩

private theorem bin_pos {k b c : Nat} (j : Fin 8) (even : 2∣k)
    (form : k=2^b*41^c*Supplier8191.anchors j) : 1≤b := by
  apply Nat.le_of_not_gt
  intro no
  have bz : b=0 := by omega
  rw [bz,Nat.pow_zero,Nat.one_mul] at form
  have odd : 41^c%2=1 := by
    rw [Nat.pow_mod]; change 1^c%2=1; simp
  have oddA : ∀ r : Fin 8, Supplier8191.anchors r%2=1 := by decide +kernel
  have he : k%2=0 := Nat.mod_eq_zero_of_dvd even
  rw [form,Nat.mul_mod,odd,oddA] at he
  contradiction

/-- Raw prime support of a small even multiplier suffices. Products of
two nontrivial anchors already exceed the cutoff; no squarefree premise
is required here. -/
theorem classify {p k : Nat} (i : Fin 5) (even : 2∣k)
    (eqp : p+1=k*Supplier8191.child i) (large : 18128<p) (prime : Prime p)
    (support : k<36258 → ∀ q, Prime q → q∣k → Allowed q) :
    36258≤k ∨ p ∈ Supplier8191.candidates i := by
  by_cases small : k<36258
  · have kpos : 0<k := by
      cases k with
      | zero => simp at eqp
      | succ k => omega
    obtain ⟨j,b,c,form⟩ := smooth k kpos small (support small)
    exact Supplier8191.classify i j (bin_pos j even form) eqp form large prime.2
  · omega

private theorem below_half {k q : Nat} (positive : 0<k) (even : 2∣k)
    (qprime : Prime q) (q2 : q≠2) (qd : q∣k) : 2*q≤k := by
  obtain ⟨t,eq⟩ := qd
  have qodd : q%2=1 := by
    have qbig := qprime.1
    have hn := qprime.2 2 (by decide) (by omega)
    omega
  have ke : k%2=0 := Nat.mod_eq_zero_of_dvd even
  rw [eq,Nat.mul_mod,qodd,Nat.one_mul,Nat.mod_mod] at ke
  have tn : t≠0 := by intro ht; rw [ht,Nat.mul_zero] at eq; omega
  have h : 2≤t := by omega
  calc 2*q = q*2 := Nat.mul_comm ..
       _ ≤ q*t := Nat.mul_le_mul_left q h
       _ = k := eq.symm

/-- The restricted catalogue, six already occupied primes, and the
single use of 8191 are sufficient for classification of the supplier. -/
theorem from_catalog {k p : Nat} (i : Fin 5) (even : 2∣k)
    (eqp : p+1=k*Supplier8191.child i) (large : 18128<p) (prime : Prime p)
    (low : ∀ q, Prime q → q≠2 → q≠41 → q≤18128 → q∣p+1 →
      q ∈ ([8191,3,5,7,13,127,163,1303,3301,3361] : List Nat))
    (occupied : ∀ q ∈ ([3,5,7,13,127,163] : List Nat), ¬q∣p+1)
    (unique8191 : ¬8191∣k) : 36258≤k ∨ p ∈ Supplier8191.candidates i := by
  apply classify i even eqp large prime
  intro ksmall q hq hd
  by_cases q2 : q=2
  · exact Or.inl q2
  by_cases q41 : q=41
  · exact Or.inr (Or.inl q41)
  have kp : 0<k := by cases k <;> simp_all
  have bound := below_half kp even hq q2 hd
  have hsucc : q∣p+1 := Nat.dvd_trans hd (eqp ▸ Nat.dvd_mul_right ..)
  have lowq := low q hq q2 q41 (by omega) hsucc
  have unoccupied : q ∉ ([3,5,7,13,127,163] : List Nat) := fun h => occupied q h hsucc
  have qother : q≠8191 := fun h => unique8191 (h ▸ hd)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at lowq
  rcases lowq with eq|eq|eq|eq|eq|eq|eq|eq|eq|eq
  · exact (qother eq).elim
  · subst q; exact (unoccupied (by decide)).elim
  · subst q; exact (unoccupied (by decide)).elim
  · subst q; exact (unoccupied (by decide)).elim
  · subst q; exact (unoccupied (by decide)).elim
  · subst q; exact (unoccupied (by decide)).elim
  · subst q; exact (unoccupied (by decide)).elim
  · exact Or.inr (Or.inr (Or.inl eq))
  · exact Or.inr (Or.inr (Or.inr (Or.inl eq)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr eq)))

end SupplierSupport
