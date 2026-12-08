import Init

namespace SupplierObstructions

/-- Repeated squaring, using a bound on the exponent's binary length. -/
private def fast (p x : Nat) : Nat → Nat → Nat
  | 0, _ => 1 % p
  | fuel+1, n =>
    let w := fast p x fuel (n/2)
    (w*w*x^(n%2))%p

private theorem fast_eq (p x fuel n : Nat) (h : n < 2^fuel) :
    fast p x fuel n = x^n%p := by
  induction fuel generalizing n with
  | zero =>
    have : n=0 := by simpa using h
    simp [this, fast]
  | succ fuel ih =>
    have hh : n/2<2^fuel := by rw [Nat.pow_succ] at h; omega
    have he : n/2+n/2+n%2=n := by omega
    rw [fast,ih _ hh]
    calc
      _ = (x^(n/2)*x^(n/2)*x^(n%2))%p := by
        let u := x^(n/2)
        let v := x^(n%2)
        change ((u%p)*(u%p)*v)%p=(u*u*v)%p
        rw [Nat.mul_mod ((u%p)*(u%p)) v p,← Nat.mul_mod u u p,← Nat.mul_mod (u*u) v p]
      _ = _ := by rw [← Nat.pow_add,← Nat.pow_add,he]

private theorem power_one {x p : Nat} (hp : 1<p) (h : x%p=1) (n : Nat) : x^n%p=1 := by
  rw [Nat.pow_mod,h,Nat.one_pow,Nat.mod_eq_of_lt hp]

private theorem period {x p s : Nat} (hp : 1<p) (h : x^s%p=1) (n : Nat) :
    x^n%p=x^(n%s)%p := by
  conv => lhs; rw [← Nat.div_add_mod n s,Nat.pow_add,Nat.pow_mul,Nat.mul_mod,
    power_one hp h,Nat.one_mul,Nat.mod_mod]

private theorem neg_residue {z p : Nat} (hp : 1<p) (h : p∣z+1) : z%p=p-1 := by
  have hh := Nat.mod_eq_zero_of_dvd h
  rw [Nat.add_mod,Nat.mod_eq_of_lt hp] at hh
  have small := Nat.mod_lt z (Nat.zero_lt_of_lt hp)
  apply Decidable.byContradiction
  intro no
  have lt : z%p+1<p := by omega
  rw [Nat.mod_eq_of_lt lt] at hh
  omega

private theorem odd_transfer {x p d n : Nat} (hp : 1<p)
    (sq : (p-1)^2%p=1) (odd : d%2=1) (h : p∣x^n+1) :
    (x^d%p)^n%p=p-1 := by
  have hm : x^n%p=p-1 := neg_residue hp h
  calc
    _ = (x^n)^d%p := by rw [← Nat.pow_mod,← Nat.pow_mul,Nat.mul_comm d n,Nat.pow_mul]
    _ = (p-1)^d%p := by rw [Nat.pow_mod (x^n),hm]
    _ = p-1 := by rw [period hp sq,odd,Nat.pow_one,Nat.mod_eq_of_lt (by omega : p-1<p)]

structure Sample where
  q : Nat
  binaryOdd : Nat
  repeatedOdd : Nat

def rows : List Sample := [
  ⟨8191,13,1365⟩,
  ⟨26407,1467,1467⟩,
  ⟨41983,20991,20991⟩,
  ⟨52813,4401,13203⟩,
  ⟨53791,26895,5379⟩,
  ⟨107581,8965,26895⟩,
  ⟨131071,17,65535⟩,
  ⟨166783,83391,3971⟩,
  ⟨215161,8965,8965⟩,
  ⟨262111,43685,131055⟩,
  ⟨524221,43685,131055⟩,
  ⟨524287,19,4161⟩,
  ⟨541363,90227,270681⟩,
  ⟨671743,335871,335871⟩,
  ⟨860647,430323,143441⟩,
  ⟨1048447,524223,524223⟩,
  ⟨2096893,174741,524223⟩,
  ⟨27538141,327835,6884535⟩]

private def ok (t : Sample) : Bool :=
  let p := t.q
  let z := fast p 2 25 t.binaryOdd
  let v := fast p 41 25 t.repeatedOdd
  decide (1<p ∧ (p-1)^2%p=1 ∧ t.binaryOdd<2^25 ∧ t.repeatedOdd<2^25 ∧
    t.binaryOdd%2=1 ∧ t.repeatedOdd%2=1 ∧ z^12%p=1 ∧
    z^2%p≠p-1 ∧ z^10%p≠p-1 ∧ v^8%p=1)

private theorem checked : rows.all ok = true := by decide +kernel

/-- The two nonordinary factors in the unitary balance supply none of the
listed primes whenever a is two modulo four, three does not divide it,
and the repeated-prime exponent is a multiple of eight. -/
theorem no_special_supplier (t : Sample) (ht : t∈rows) {a e : Nat}
    (ha : a%4=2) (ha3 : ¬3∣a) (he : 8∣e) :
    ¬t.q∣2^a+1 ∧ ¬t.q∣41^e+1 := by
  have h := List.all_eq_true.mp checked t ht
  simp only [ok,decide_eq_true_eq] at h
  obtain ⟨hp,sq,bmax,vmax,bodd,vodd,be,br2,br10,ve⟩ := h
  rw [fast_eq _ _ _ _ bmax] at be br2 br10
  rw [fast_eq _ _ _ _ vmax] at ve
  constructor
  · intro hd
    have bad := odd_transfer hp sq bodd hd
    rw [period hp be] at bad
    have residues : a%12=2 ∨ a%12=10 := by
      have no : a%3≠0 := fun h => ha3 (Nat.dvd_of_mod_eq_zero h)
      omega
    rcases residues with r|r
    · rw [r] at bad; exact br2 bad
    · rw [r] at bad; exact br10 bad
  · intro hd
    have bad := odd_transfer hp sq vodd hd
    rw [period hp ve,Nat.mod_eq_zero_of_dvd he,Nat.pow_zero,Nat.mod_eq_of_lt hp] at bad
    have small : 2<t.q := by
      have cert : rows.all (fun s => decide (2<s.q)) = true := by decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp cert t ht)
    omega

private theorem product_dvd {q : Nat} (ps : List Nat) (mem : q ∈ ps) : q ∣ ps.prod := by
  induction ps with
  | nil => simp at mem
  | cons x xs ih =>
    rw [List.prod_cons]
    rcases List.mem_cons.mp mem with eq|contained
    · subst x; exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (ih contained) (Nat.dvd_mul_left ..)

private theorem extract {q : Nat} (prime : ∀ u v, q∣u*v → q∣u ∨ q∣v)
    (large : 1<q) (ps : List Nat) (dvd : q ∣ (ps.map (fun p => p+1)).prod) :
    ∃ p ∈ ps, q ∣ p+1 := by
  induction ps with
  | nil =>
    have h : q∣1 := dvd
    have := Nat.eq_one_of_dvd_one h
    omega
  | cons p ps ih =>
    change q∣(p+1)*(ps.map _).prod at dvd
    rcases prime _ _ dvd with hp | hrest
    · exact ⟨p,by simp,hp⟩
    · obtain ⟨r,hr,hd⟩ := ih hrest
      exact ⟨r,List.mem_cons_of_mem _ hr,hd⟩

theorem exists_ordinary_supplier (t : Sample) (ht : t ∈ rows) (ps : List Nat)
    (mem : t.q ∈ ps) (prime : ∀ u v, t.q∣u*v → t.q∣u ∨ t.q∣v) {a e K : Nat}
    (ha : a%4=2) (ha3 : ¬3∣a) (he : 8∣e)
    (bal : (2^a+1)*(41^e+1)*(ps.map (fun p => p+1)).prod = K*ps.prod) :
    ∃ p ∈ ps, t.q ∣ p+1 := by
  have no := no_special_supplier t ht ha ha3 he
  have h : t.q ∣ K*ps.prod := Nat.dvd_trans (product_dvd ps mem) (Nat.dvd_mul_left ..)
  rw [← bal] at h
  rcases prime _ _ h with special|ordinary
  · exact ((prime _ _ special).elim no.1 no.2).elim
  · have h := List.all_eq_true.mp checked t ht
    simp only [ok,decide_eq_true_eq] at h
    exact extract prime h.1 ps ordinary

end SupplierObstructions
