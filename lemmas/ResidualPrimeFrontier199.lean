import ResidualOddTableCases6070
import Mathlib.NumberTheory.LucasPrimality

/-!
Numerical components and prime-successor obstructions for exponents 199 through 499.
The Lucas certificates use the radix-16 verifier of W154's Repeated53Levels.
Candidate factors come from the Cunningham factorizations indexed by FactorDB.
All displayed multiplies, divisions and primality certificates are checked in Lean.
-/

namespace ResidualOddChains6070

private theorem prime_two_mod_three {n : ℕ} (h : n % 3 = 2) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p % 3 = 2 := by
  induction n using Nat.recOnMul with
  | zero => omega
  | one => omega
  | prime p hp => exact ⟨p, hp, dvd_refl _, h⟩
  | mul x y ihx ihy =>
    by_cases hx : x % 3 = 2
    · obtain ⟨p, hp, hd, hm⟩ := ihx hx
      exact ⟨p, hp, dvd_mul_of_dvd_left hd y, hm⟩
    have hy : y % 3 = 2 := by
      by_contra hn
      rw [Nat.mul_mod] at h
      rcases (show x % 3 = 0 ∨ x % 3 = 1 by omega) with h₁ | h₁ <;>
        rcases (show y % 3 = 0 ∨ y % 3 = 1 by omega) with h₂ | h₂ <;>
        simp [h₁, h₂] at h
    obtain ⟨p, hp, hd, hm⟩ := ihy hy
    exact ⟨p, hp, dvd_mul_of_dvd_right hd x, hm⟩

private theorem powMod_eq (v b : ℕ) : ∀ (f e : ℕ), e < 16 ^ f →
    @Nat.rec (fun _ => ℕ → ℕ) (fun _ => 1 % v)
      (fun _ ih n => (ih (n / 16)) ^ 16 * b ^ (n % 16) % v) f e = b ^ e % v
  | 0, e, h => by
    have he : e = 0 := by rw [pow_zero] at h; omega
    rw [he, pow_zero]
    rfl
  | f + 1, e, h => by
    have hlt : e / 16 < 16 ^ f := by rw [pow_succ] at h; omega
    change (@Nat.rec (fun _ => ℕ → ℕ) (fun _ => 1 % v)
      (fun _ ih n => (ih (n / 16)) ^ 16 * b ^ (n % 16) % v) f (e / 16)) ^ 16 * b ^ (e % 16) % v = b ^ e % v
    rw [powMod_eq v b f (e / 16) hlt]
    conv_rhs => rw [← Nat.div_add_mod e 16, pow_add, pow_mul']
    rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]

private theorem prime_dvd_prod_pow {q : ℕ} (hq : q.Prime) :
    ∀ (es : List (ℕ × ℕ)), (∀ e ∈ es, e.1.Prime) → q ∣ (es.map (fun e => e.1 ^ e.2)).prod →
      ∃ e ∈ es, q = e.1
  | [], _, hd => by
    rw [List.map_nil, List.prod_nil, Nat.dvd_one] at hd
    exact absurd hd hq.ne_one
  | e :: t, hp, hd => by
    rw [List.map_cons, List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with h1 | h2
    · exact ⟨e, List.mem_cons_self,
        (Nat.prime_dvd_prime_iff_eq hq (hp e List.mem_cons_self)).mp (hq.dvd_of_dvd_pow h1)⟩
    · obtain ⟨x, hx, rfl⟩ := prime_dvd_prod_pow hq t (fun a ha => hp a (List.mem_cons_of_mem _ ha)) h2
      exact ⟨x, List.mem_cons_of_mem _ hx, rfl⟩

private theorem prime_of_lucas (p g fuel : ℕ) (es : List (ℕ × ℕ)) (hp2 : 2 ≤ p) (hlt : p < 16 ^ fuel)
    (hfac : p - 1 = (es.map (fun e => e.1 ^ e.2)).prod)
    (hpr : ∀ e ∈ es, e.1.Prime)
    (hferm : @Nat.rec (fun _ => ℕ → ℕ) (fun _ => 1 % p)
      (fun _ ih n => (ih (n / 16)) ^ 16 * g ^ (n % 16) % p) fuel (p - 1) = 1)
    (hord : es.all (fun e =>
      @Nat.rec (fun _ => ℕ → ℕ) (fun _ => 1 % p)
        (fun _ ih n => (ih (n / 16)) ^ 16 * g ^ (n % 16) % p) fuel ((p - 1) / e.1) != 1) = true) :
    p.Prime := by
  have : NeZero p := ⟨by omega⟩
  have h1p : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
  have hcast : ∀ e : ℕ, (g : ZMod p) ^ e = 1 ↔ g ^ e % p = 1 := fun e => by
    rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
    change g ^ e % p = 1 % p ↔ g ^ e % p = 1
    rw [h1p]
  refine lucas_primality p (g : ZMod p) ?_ ?_
  · rw [hcast, ← powMod_eq p g fuel (p - 1) (by omega)]
    exact hferm
  · intro q hq hqd
    rw [hfac] at hqd
    obtain ⟨e, he, rfl⟩ := prime_dvd_prod_pow hq es hpr hqd
    have hne := List.all_eq_true.mp hord e he
    rw [bne_iff_ne] at hne
    intro heq
    rw [hcast, ← powMod_eq p g fuel ((p - 1) / e.1) (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))] at heq
    exact hne heq


private theorem prime_5347 : Nat.Prime 5347 :=
  prime_of_lucas 5347 3 4 [(2, 1), (3, 5), (11, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 11))
    (by decide +kernel) (by decide +kernel)

private theorem prime_20857 : Nat.Prime 20857 :=
  prime_of_lucas 20857 10 4 [(2, 3), (3, 1), (11, 1), (79, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 79))
    (by decide +kernel) (by decide +kernel)

private theorem prime_153649 : Nat.Prime 153649 :=
  prime_of_lucas 153649 7 5 [(2, 4), (3, 2), (11, 1), (97, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 97))
    (by decide +kernel) (by decide +kernel)

private theorem prime_599479 : Nat.Prime 599479 :=
  prime_of_lucas 599479 6 5 [(2, 1), (3, 1), (11, 1), (31, 1), (293, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 31)
      · exact (by norm_num : Nat.Prime 293))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1451 : Nat.Prime 1451 :=
  prime_of_lucas 1451 2 3 [(2, 1), (5, 2), (29, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 29))
    (by decide +kernel) (by decide +kernel)

private theorem prime_220553 : Nat.Prime 220553 :=
  prime_of_lucas 220553 3 5 [(2, 3), (19, 1), (1451, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 19)
      · exact prime_1451)
    (by decide +kernel) (by decide +kernel)

private theorem prime_33057806959 : Nat.Prime 33057806959 :=
  prime_of_lucas 33057806959 3 9 [(2, 1), (3, 2), (11, 1), (757, 1), (220553, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 757)
      · exact prime_220553)
    (by decide +kernel) (by decide +kernel)

private theorem prime_29527 : Nat.Prime 29527 :=
  prime_of_lucas 29527 3 4 [(2, 1), (3, 1), (7, 1), (19, 1), (37, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 19)
      · exact (by norm_num : Nat.Prime 37))
    (by decide +kernel) (by decide +kernel)

private theorem prime_81197 : Nat.Prime 81197 :=
  prime_of_lucas 81197 2 5 [(2, 2), (53, 1), (383, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 53)
      · exact (by norm_num : Nat.Prime 383))
    (by decide +kernel) (by decide +kernel)

private theorem prime_71925114571 : Nat.Prime 71925114571 :=
  prime_of_lucas 71925114571 2 10 [(2, 1), (3, 1), (5, 1), (29527, 1), (81197, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact prime_29527
      · exact prime_81197)
    (by decide +kernel) (by decide +kernel)

private theorem prime_242099935645987 : Nat.Prime 242099935645987 :=
  prime_of_lucas 242099935645987 3 12 [(2, 1), (3, 2), (11, 1), (17, 1), (71925114571, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 17)
      · exact prime_71925114571)
    (by decide +kernel) (by decide +kernel)

private theorem prime_267823007376498379256993682056860433753700498963798805883563 : Nat.Prime 267823007376498379256993682056860433753700498963798805883563 :=
  prime_of_lucas 267823007376498379256993682056860433753700498963798805883563 3 50 [(2, 1), (3, 2), (7, 1), (19, 1), (23, 1), (67, 1), (73, 1), (89, 1), (199, 1), (683, 1), (5347, 1), (20857, 1), (153649, 1), (599479, 1), (33057806959, 1), (242099935645987, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 19)
      · exact (by norm_num : Nat.Prime 23)
      · exact (by norm_num : Nat.Prime 67)
      · exact (by norm_num : Nat.Prime 73)
      · exact (by norm_num : Nat.Prime 89)
      · exact (by norm_num : Nat.Prime 199)
      · exact (by norm_num : Nat.Prime 683)
      · exact prime_5347
      · exact prime_20857
      · exact prime_153649
      · exact prime_599479
      · exact prime_33057806959
      · exact prime_242099935645987)
    (by decide +kernel) (by decide +kernel)

private theorem prime_14713 : Nat.Prime 14713 :=
  prime_of_lucas 14713 5 4 [(2, 3), (3, 1), (613, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 613))
    (by decide +kernel) (by decide +kernel)

private theorem prime_197002597249 : Nat.Prime 197002597249 :=
  prime_of_lucas 197002597249 7 10 [(2, 7), (3, 2), (59, 1), (197, 1), (14713, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 59)
      · exact (by norm_num : Nat.Prime 197)
      · exact prime_14713)
    (by decide +kernel) (by decide +kernel)

/-- An odd 2 modulo 3 divisor of a supported successor forces q to divide that divisor. -/
theorem forced_factor_of_successor {a q j b v D : ℕ} (S : Finset ℕ) (ha : Odd a)
    (hq : q.Prime) (avoid : ¬q ∣ 2^a+1) (pr : ∀ p ∈ S, p.Prime)
    (bal : (2^a+1)*(∏ p ∈ S, (1+p)) = 2^b*q^j*(∏ p ∈ S,p)) (vm : v ∈ S)
    (res : D%3=2) (odd : ¬2 ∣ D) (div : D ∣ 1+v) : q ∣ D ∧ q%3=2 := by
  obtain ⟨r,hr,rd,rem⟩ := prime_two_mod_three res
  have r2 : r ≠ 2 := by rintro rfl; exact odd rd
  have eq := successor_forces S ha hq avoid pr bal vm hr r2 rem (rd.trans div)
  exact eq ▸ ⟨rd,rem⟩

theorem index_199_excluded {a q j b : ℕ} (S : Finset ℕ) (ha : Odd a)
    (hq : q.Prime) (avoid : ¬q ∣ 2^a+1) (pr : ∀ p ∈ S, p.Prime)
    (supply : 2^a+1 ∣ ∏ p ∈ S, p)
    (bal : (2^a+1)*(∏ p ∈ S, (1+p)) = 2^b*q^j*(∏ p ∈ S, p)) : ¬199 ∣ a := by
  intro hd
  have mem : 267823007376498379256993682056860433753700498963798805883563 ∈ S := seed_mem S ha hd pr supply prime_267823007376498379256993682056860433753700498963798805883563 (by decide)
  obtain ⟨div,res⟩ := forced_factor_of_successor S ha hq avoid pr bal mem (D := 66955751844124594814248420514215108438425124740949701470891) (by decide) (by decide) (by decide)
  have diff : q ≠ 197002597249 := by rintro rfl; norm_num at res
  have mid : 197002597249 ∈ S := (successor_mem_or_eq S hq pr bal mem prime_197002597249 (by decide) (by decide)).resolve_right diff
  have five : q=5 := successor_forces S ha hq avoid pr bal mid (by norm_num : Nat.Prime 5) (by decide) (by decide) (by decide)
  exact (by decide : ¬5 ∣ 66955751844124594814248420514215108438425124740949701470891) (five ▸ div)

/-- A short divisor for each of twenty odd components suffices; these divisors need not be prime. -/
theorem direct_components_through_499 (d : ℕ) (mem : d ∈ [211, 223, 229, 241, 271, 283, 307, 331, 337, 349, 367, 373, 379, 397, 409, 421, 439, 463, 487, 499]) : ∃ D : ℕ, D%3=2 ∧ D ∣ 2^d+1 := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨4643, by decide, by decide⟩
  · exact ⟨219256122131, by decide, by decide⟩
  · exact ⟨18754643, by decide, by decide⟩
  · exact ⟨2411, by decide, by decide⟩
  · refine ⟨115417966565804897, by decide, 32874216146973033735889608573176035543892422291892745956899526817, ?_⟩
    calc
      (2:ℕ)^271+1 = 2^135*2^136+1 := by rw [← pow_add]
      _ = _ := by decide
  · refine ⟨2486265371, by decide, 6250881872498972503026385615290038664637482380965485510120351218901015004179, ?_⟩
    calc
      (2:ℕ)^283+1 = 2^141*2^142+1 := by rw [← pow_add]
      _ = _ := by decide
  · refine ⟨1249678499, by decide, 208646147932816614013266341806846117958686231977205394874466810777193988011237359371, ?_⟩
    calc
      (2:ℕ)^307+1 = 2^153*2^154+1 := by rw [← pow_add]
      _ = _ := by decide
  · refine ⟨5297, by decide, 825845091479332423776666878277372612933044905000268996196250936911441570398103048224849226740817, ?_⟩
    calc
      (2:ℕ)^331+1 = 2^165*2^166+1 := by rw [← pow_add]
      _ = _ := by decide
  · refine ⟨21569, by decide, 12980114644732047212187875426355210476387671526465352675715083574596596221313928238333241534561217, ?_⟩
    calc
      (2:ℕ)^337+1 = 2^168*2^169+1 := by rw [← pow_add]
      _ = _ := by decide
  · refine ⟨131282633, by decide, 8734965789382330226461945257077860941426140459752513966327857087490478942818296491928290900099961, ?_⟩
    calc
      (2:ℕ)^349+1 = 2^174*2^175+1 := by rw [← pow_add]
      _ = _ := by decide
  · refine ⟨146264881313513, by decide, 2055267456517450604391480857626027134888098812455824036537318094759866159342924987914734159987033, ?_⟩
    calc
      (2:ℕ)^367+1 = 2^183*2^184+1 := by rw [← pow_add]
      _ = _ := by decide
  · refine ⟨694579497316894264425661243659806371972188318857, by decide, 27699148783404904368976181203688788586135336072613791265888504249, ?_⟩
    calc
      (2:ℕ)^373+1 = 2^186*2^187+1 := by rw [← pow_add]
      _ = _ := by decide
  · refine ⟨728040923721821697586308784409, by decide, 1691268517355765677352867265468559547931171160005267110658240018338439761856001780521, ?_⟩
    calc
      (2:ℕ)^379+1 = 2^189*2^190+1 := by rw [← pow_add]
      _ = _ := by decide
  · refine ⟨13499, by decide, 23911492315050268442624631194931215963494571753733827624552368291546111026898670222142800885992831241535513482227827, ?_⟩
    calc
      (2:ℕ)^397+1 = 2^198*2^199+1 := by rw [← pow_add]
      _ = _ := by decide
  · refine ⟨176596029450915408652219208387, by decide, 7486645887177073547066702588966666150659173948594784718982974987079774883658290377718830558699, ?_⟩
    calc
      (2:ℕ)^409+1 = 2^204*2^205+1 := by rw [← pow_add]
      _ = _ := by decide
  · refine ⟨4211, by decide, 1286005817223869988747112373166578095054450525491187781614781033219646697175935061743042035602504776412127097817380990555323, ?_⟩
    calc
      (2:ℕ)^421+1 = 2^210*2^211+1 := by rw [← pow_add]
      _ = _ := by decide
  · refine ⟨5612260289, by decide, 252947441901844622036586382973667324174147152174683836458691651618563429319320424519331643551523713725934121586896809870401, ?_⟩
    calc
      (2:ℕ)^439+1 = 2^219*2^220+1 := by rw [← pow_add]
      _ = _ := by decide
  · refine ⟨88119307925269041107418404833666787, by decide, 270281869870299820059954469803072623935810154857308227470828759098350185775965609358876191745859531656907, ?_⟩
    calc
      (2:ℕ)^463+1 = 2^231*2^232+1 := by rw [← pow_add]
      _ = _ := by decide
  · refine ⟨227020551154913939039124941009, by decide, 1760121770507814550053489222407233655046120873185856193460092053419069050752591124777041098054961042857656980596191281, ?_⟩
    calc
      (2:ℕ)^487+1 = 2^243*2^244+1 := by rw [← pow_add]
      _ = _ := by decide
  · refine ⟨163673, by decide, 9999788016032399571136319664292825182579417637738248793274673794994085146617568428767329041216034890149525835438832522802225341216588542561474793, ?_⟩
    calc
      (2:ℕ)^499+1 = 2^249*2^250+1 := by rw [← pow_add]
      _ = _ := by decide

/-- The twenty direct-component indices cannot divide any admissible odd exponent. -/
theorem direct_indices_through_499 {a q j b : ℕ} (S : Finset ℕ) (ha : Odd a)
    (hq : q.Prime) (avoid : ¬q ∣ 2^a+1) (pr : ∀ p ∈ S, p.Prime)
    (supply : 2^a+1 ∣ ∏ p ∈ S, p)
    (bal : (2^a+1)*(∏ p ∈ S, (1+p)) = 2^b*q^j*(∏ p ∈ S, p)) {d : ℕ} (mem : d ∈ [211, 223, 229, 241, 271, 283, 307, 331, 337, 349, 367, 373, 379, 397, 409, 421, 439, 463, 487, 499]) : ¬d ∣ a := by
  intro hd
  obtain ⟨D,res,div⟩ := direct_components_through_499 d mem
  obtain ⟨r,hr,rd,rem⟩ := prime_two_mod_three res
  exact support_residue S ha hq avoid pr bal (seed_mem S ha hd pr supply hr (rd.trans div)) rem

end ResidualOddChains6070
