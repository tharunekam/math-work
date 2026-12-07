module
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Rat.Cast.Order
public section
open Finset
namespace MathFleet.W406.Outer61Rows

private theorem fromFinite {m n : ℕ} (S : Finset (Finset ℕ))
    (P : Fin m → Fin n → Finset ℕ → Prop)
    (d : ∀ k j U, Decidable (P k j U))
    (empty : ((((Finset.univ : Finset (Fin m)).product
      (Finset.univ : Finset (Fin n))).product S).filter
        (fun t => @decide (P t.1.1 t.1.2 t.2) (d t.1.1 t.1.2 t.2) = false)).card = 0) :
    ∀ k j U, U ∈ S → P k j U := by
  intro k j U member
  let : Decidable (P k j U) := d k j U
  by_cases good : P k j U
  · exact good
  · have failed : @decide (P k j U) (d k j U) = false := by simp [good]
    have found : ((k,j),U) ∈ (((Finset.univ : Finset (Fin m)).product
        (Finset.univ : Finset (Fin n))).product S).filter
          (fun t => @decide (P t.1.1 t.1.2 t.2) (d t.1.1 t.1.2 t.2) = false) :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_univ _⟩,member⟩,failed⟩
    exact False.elim ((Nat.ne_of_gt (Finset.card_pos.mpr ⟨_,found⟩)) empty)
private abbrev Family := ℕ → ℕ → ℕ → ℕ → Finset ℕ → Prop
private abbrev v (k j : ℕ) (U : Finset ℕ) := 2^k*3^j*(∏f∈U,f)-1
private abbrev step (W : Family) (l b c D : ℕ) (X : Finset ℕ) : Prop :=
  let K := 3^(c+1)*(∏f∈X,f)
  2*K ≤ D ∨ ∃ z H e : ℕ, ∃ cost : ℕ→ℚ, ∃ rate : ℚ,
  2 ≤ e ∧ 2 ≤ H ∧ ((D:ℚ)/K)/2 ≤ 1 ∧ 2/((H:ℚ)-1) ≤ rate ∧
  (∀ f∈X, 2/((H:ℚ)-1) ≤ cost f) ∧
  (∀ k : Fin e, let q:=2^k.val-1; q<z ∨ ¬q.Prime ∨ q∈({23,137,547}:Finset ℕ)) ∧
  (∀ j : Fin (c+2), ∀ U∈X.powerset, let q:=v 1 j U
   1 ≤ j.val → min (b+1) z ≤ q → q ≤ max (z-1) H → q%2097152=1 → ¬q.Prime) ∧
  (∀ k : Fin ((H+1).log2+1), ∀ j : Fin (c+1), ∀ U∈X.powerset, let q:=v k j U
   1 ≤ k.val → z ≤ q → q ≤ H → q.Prime → j.val≠0 ∨ U.Nonempty →
   2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate+∑f∈U,cost f) ∧
  (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ)+8/(3*((2:ℚ)^e-2))+
   ((c:ℚ)*rate+∑f∈X,cost f)<1-((D:ℚ)/K)/2-1/(2:ℚ)^100 ∧
  ∀ k : Fin ((z+1).log2+1), ∀ j : Fin (c+1), ∀ U∈X.powerset, let y:=v k j U
   1 ≤ k.val → b<y → y<z → y.Prime → y∉({23,137,547}:Finset ℕ) →
   W l y (c-j.val) (D*2^k.val) (insert y (X \ U))
private abbrev valid (W : Family) : Prop :=
  (∀ b c D X, ¬W 0 b c D X) ∧ ∀ l b c D X, W (l+1) b c D X → step W l b c D X
private abbrev has : Family := fun l b c D X => ∃ W : Family, W l b c D X ∧ valid W
private theorem transport {A B : Family}
    (inside : ∀ l b c D X, A l b c D X → B l b c D X)
    {l b c D : ℕ} {X : Finset ℕ} (h : step A l b c D X) : step B l b c D X := by
  rcases h with ht | ⟨z,H,e,cost,rate,he,hH,hD,hr,hc,hm,hs,hp,hb,edges⟩
  · exact Or.inl ht
  · refine Or.inr ⟨z,H,e,cost,rate,he,hH,hD,hr,hc,hm,hs,hp,hb,?_⟩
    intro k j U hU
    dsimp only [v]
    intro hk hlo hhi hprime hx
    exact inside _ _ _ _ _ (edges k j U hU hk hlo hhi hprime hx)
private theorem unfoldWitness {l b c D : ℕ} {X : Finset ℕ}
    (h : has (l+1) b c D X) : step has l b c D X := by
  obtain ⟨W, hw, hclosed⟩ := h
  exact transport (fun _ _ _ _ _ ht => ⟨W, ht, hclosed⟩) (hclosed.2 l b c D X hw)
private theorem extend {l b c D : ℕ} {X : Finset ℕ} (row : step has l b c D X) :
    has (l+1) b c D X := by
  let W : Family := fun t p j n S =>
    (t=l+1 ∧ p=b ∧ j=c ∧ n=D ∧ S=X) ∨ has t p j n S
  have includeOld : ∀ t p j n S, has t p j n S → W t p j n S :=
    fun _ _ _ _ _ h => Or.inr h
  refine ⟨W, Or.inl ⟨rfl,rfl,rfl,rfl,rfl⟩, ?_, ?_⟩
  · intro p j n S h
    rcases h with ⟨h,_,_,_,_⟩ | ⟨Q,hq,hz,_⟩
    · omega
    · exact hz p j n S hq
  · intro t p j n S h
    rcases h with ⟨ht,rfl,rfl,rfl,rfl⟩ | h
    · obtain rfl : t=l := by omega
      exact transport includeOld row
    · exact transport includeOld (unfoldWitness h)
private abbrev composite (ds : List ℕ) (q : ℕ) : Bool :=
  ds.any fun d => decide (1<d ∧ d<q ∧ q%d=0)
private theorem soundFactor {ds : List ℕ} {q : ℕ} (h : composite ds q = true) : ¬q.Prime := by
  change (ds.any fun d => decide (1<d ∧ d<q ∧ q%d=0)) = true at h
  obtain ⟨d,_,hd⟩ := List.any_eq_true.mp h
  obtain ⟨big,small,divides⟩ : 1<d ∧ d<q ∧ q%d=0 := of_decide_eq_true hd
  intro prime
  have hdq : d ∣ q := Nat.dvd_of_mod_eq_zero divides
  rcases (Nat.dvd_prime prime).1 hdq with h | h <;> omega
private theorem checked (l b c D : ℕ) (X : Finset ℕ) (z H e : ℕ) (cost : ℕ → ℚ)
    (rate : ℚ) (ds : List ℕ) (cs : Finset (ℕ × ℕ × ℕ × Finset ℕ))
    (scalars :
      2 ≤ e ∧ 2 ≤ H ∧ ((D:ℚ)/(3^(c+1)*(∏f∈X,f):ℕ))/2 ≤ 1 ∧
      2/((H:ℚ)-1) ≤ rate ∧ (∀ f∈X, 2/((H:ℚ)-1) ≤ cost f) ∧
      (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ)+8/(3*((2:ℚ)^e-2))+
        ((c:ℚ)*rate+∑f∈X,cost f)<1-((D:ℚ)/(3^(c+1)*(∏f∈X,f):ℕ))/2-1/(2:ℚ)^100)
    (mersenne : ∀ k : Fin e, let q := 2^k.val-1
      q < z ∨ q∈({23,137,547}:Finset ℕ) ∨ composite ds q = true)
    (special : ∀ _ : Fin 1, ∀ j : Fin (c+2), ∀ U∈X.powerset, let q := v 1 j U
      1 ≤ j.val → min (b+1) z ≤ q → q ≤ max (z-1) H → q%2097152≠1)
    (prices : ∀ k : Fin ((H+1).log2+1), ∀ j : Fin (c+1), ∀ U∈X.powerset,
      let q := v k j U
      1 ≤ k.val → z ≤ q → q ≤ H → j.val≠0 ∨ U.Nonempty →
      2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate + ∑f∈U,cost f ∨ composite ds q = true)
    (edges : ∀ k : Fin ((z+1).log2+1), ∀ j : Fin (c+1), ∀ U∈X.powerset,
      let y := v k j U
      1 ≤ k.val → b < y → y < z → y∉({23,137,547}:Finset ℕ) →
      (y,c-j.val,D*2^k.val,insert y (X \ U)) ∈ cs ∨ composite ds y = true)
    (sub : ∀ t∈cs, has l t.1 t.2.1 t.2.2.1 t.2.2.2) :
    has (l+1) b c D X := by
  apply extend
  obtain ⟨he,hH,hD,hr,hc,hb⟩ := scalars
  refine Or.inr ⟨z,H,e,cost,rate,he,hH,hD,hr,hc,?_,?_,?_,hb,?_⟩
  · intro k
    rcases mersenne k with small | exc | bad
    · exact Or.inl small
    · exact Or.inr (Or.inr exc)
    · exact Or.inr (Or.inl (soundFactor bad))
  · intro j U hU
    dsimp only [v]
    intro hj hlo hhi eq1
    exact False.elim (special (0:Fin 1) j U hU hj hlo hhi eq1)
  · intro k j U hU
    dsimp only [v]
    intro hk hlo hhi prime used
    rcases prices k j U hU hk hlo hhi used with paid | bad
    · exact paid
    · exact False.elim (soundFactor bad prime)
  · intro k j U hU
    dsimp only [v]
    intro hk hlo hhi prime exc
    rcases edges k j U hU hk hlo hhi exc with member | bad
    · exact sub _ member
    · exact False.elim (soundFactor bad prime)

private def readAux : Nat → Nat → Nat × Nat
  | 0, word => (0,word)
  | n+1, word =>
    let b := word % 256
    let tail := word / 256
    if b < 128 then (b,tail) else
      let r := readAux n tail
      (b % 128 + 128*r.1,r.2)
private def readNat (word : Nat) := readAux 32 word
private def takeN : Nat → Nat → List Nat × Nat
  | 0, word => ([],word)
  | n+1, word =>
    let r := readNat word
    let tail := takeN n r.2
    (r.1 :: tail.1,tail.2)

private def atoms : Array ℕ := #[13,19,43,61,71,103,113,127,151,191,257,283,383,487,607,823,1213,1951,4831,5503,8191,9661,12211,13183,15493,15583,16381,20983,24337,24421,26161,31231,36067,48673,48847,50263,52321,71881,97687,131071,144271,147073,154591,167863,210943,262111,283111,294751,335743,341863,390751,499711,524221,524287,566911,579583,699007,781567,994183,1048447,1048573,1132447,1163263,1176583,1236727,1397761,1685503,1983103,1994623,2096893,2358007,2473453,2795521,3348481,4194271,4425571,4600447,4636663,4716013,4716031,5350231,5469823,5591041,5947243,6230527,6433303,6647623,6749383,7589863,7995391,8645407,9059551,9233407,9432061,11184127,12766801,12867583,13393927,15990781,16777183,17290813,18466303,18824263,18864121,19633183,22368223,22368253,23752423,25010143,31981567,33292033,33548287,33554167,35077927,36238303,36803071,37224163,45083263,49451767,53179303,53995063,54001663,63963007,66572383,67108351,70155853,72555877,72564391,75456487,85104223,89456671,90166183,98903533,101803453,102598471,127926013,144953257,147730423,148897663,150912511,150912967,205881343,212716957,212762623,214059007,237465127,255311743,255850591,255852511,289905631,290257567,290258431,295460863,297758947,297793303,314128657,357826687,400162471,428605663,474943423,511701181,511705021,532610821,536866807,579811327,590938111,593492863,603651967,628257313,633335071,643230463,721329463,968328631,1073733343,1150563103,1186985983,1191032383,1191172963,1191178927,1204572097,1266520351,1372301311,1600649887,1914730897,2046820351,2130434143,2147477503,2147483647,2322060511,2322071551,2382060223,2533340287,2863132543,3176288287,3201302527,4084987903,4085219953,4260888607,4261412863,4710218167,4727500831,5065660993,5557263871,8522760703,8588877823,8979949183,9288242143,9658432327,10957255807,16340961631,16374560767,18066548671,18553962463,18576572407,18907603027,19316801407,21914511613,21914550271,23082543103,26352811207,27399536767,32679903103,36254254657,37107924991,37152968191,37815206053,37820006647,44957788423,74216112127,80416936063,87533700607,92341796863,120824005663,137437872127,217867264423,274842779647,274842779713,296863367167,324161491327,549686607871,704106179071,876785176543,35184094183423]
private def divisors : Array ℕ := #[3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,97,61,71,59,137,113,67,73,79,83,103,157,233,107,131,181,227,127,139,149,89,101,173,109,163,179,223,349,383,419,167,193,239,293,353,397,443,571,821,151,191,197,211,241,263,269,271,277,281,307,347,367,431,467,479,491,509,563,647,677,683,691,761,797,911,1013,1031,1109,1291,1381,1447,1483,1511,1721,2053,2731,2953,3529,5011,8171,199,229,251,283,311,317,331,337,389,401,449,457,463,487,523,547,569,587,599,617,619,641,643,709,733,743,809,811,859,863,877,881,887,919,937,941,947,967,971,991,1009,1033,1061,1091,1103,1123,1129,1151,1201,1213,1217,1249,1289,1367,1423,1429,1453,1531,1571,1607,1613,1709,1723,1831,1861,1979,2017,2069,2111,2129,2137,2213,2221,2251,2267,2297,2339,2351,2371,2383,2389,2393,2423,2441,2531,2609,3221,3257,3457,3467,3691,3931,4003,4133,4271,4283,4421,4517,4861,5023,5119,5197,5399,5417,5479,5507,5527,5647,5743,5821,5839,5927,6091,6361,6421,6571,6581,6607,6947,6967,7127,7129,7207,7213,7247,7253,8273,8563,8747,8887,8941,9007,9013,9241,9467,10289,10303,10333,10903,11173,11351,11593,11779,11863,11897,12421,12473,13297,13367,13963,14083,14251,14303,14447,15559,15901,17209,18457,18583,18593,18719,19571,19751,20333,20509,20681,20897,21407,22643,23747,24023,24821,25033,25097,25121,26777,26951,26993,27337,27617,28627,29023,31013,32869,33601,33773,34883,37223,39181,40699,45413,45821,45893,48121,48463,49627,50053,53281,53813,58147,67003,71081,78901,88747,95723,106213,134177,145177,179951,186469,186917,192617,227663,303469,361223,375931,376793,421559,479821,543637,616211,632447,684683,768983,794137,1195837,1676561,2198003,2700917,3623821,3751141,6035647,7264003]
set_option maxRecDepth 131072 in
set_option maxHeartbeats 100000000 in
private def record (i : Nat) : Nat := if i=0 then 0x705040201000609000500018901f7100d2cd203e70a0908070503062d28 else if i=1 then 0x21081f24043823 else 0
private def decode (i : ℕ) :=
  let (l,r) := readNat (record i)
  let (power,r) := readNat r
  let (n,r) := readNat r
  let (f,r) := takeN n r
  let factors := f.map (fun x => (atoms[x]?).getD 0)
  let (z,r) := readNat r
  let (H,r) := readNat r
  let (e,r) := readNat r
  let (bits,r) := readNat r
  let M := 2^bits
  let floor := (2*M+H-2)/(H-1)
  let (costs,r) := takeN n r
  let (_n,r) := readNat r
  let (ds,r) := takeN _n r
  let (_n,r) := readNat r
  let kids := (takeN _n r).1
  (l,2^power,factors,z,H,e,M,floor,costs.map (fun x => x+floor),
    ds.map (fun x => (divisors[x]?).getD 0),kids)
private def level (i : ℕ) : ℕ := (decode i).1
private def scale (i : ℕ) : ℕ := (decode i).2.1
private def factors (i : ℕ) : List ℕ := (decode i).2.2.1
private def lower (i : ℕ) : ℕ := (factors i).foldl max 0
private def primes (i : ℕ) : Finset ℕ := (factors i).toFinset
private def cutoff (i : ℕ) : ℕ := (decode i).2.2.2.1
private def horizon (i : ℕ) : ℕ := (decode i).2.2.2.2.1
private def exponent (i : ℕ) : ℕ := (decode i).2.2.2.2.2.1
private def denominator (i : ℕ) : ℕ := (decode i).2.2.2.2.2.2.1
private def rate (i : ℕ) : ℚ := ((decode i).2.2.2.2.2.2.2.1:ℚ)/(denominator i)
private def cost (i f : ℕ) : ℚ :=
  let ds := (decode i).2.2.2.2.2.2.2.2.1
  let found := ((factors i).zip ds).find? (fun p => p.1 == f)
  (((found.map Prod.snd).getD 0 : ℕ):ℚ)/(denominator i)
private def ds (i : ℕ) : List ℕ := (decode i).2.2.2.2.2.2.2.2.2.1
private def kids (i : ℕ) : List ℕ := (decode i).2.2.2.2.2.2.2.2.2.2
private abbrev tuple (i : ℕ) : ℕ × ℕ × ℕ × Finset ℕ := (lower i,0,scale i,primes i)
private abbrev successors (i : ℕ) := ((kids i).map tuple).toFinset
private abbrev finite {m n : ℕ} (S : Finset (Finset ℕ))
    (Q : Fin m → Fin n → Finset ℕ → Prop)
    (d : ∀ k j U, Decidable (Q k j U)) :=
  ((((Finset.univ : Finset (Fin m)).product (Finset.univ : Finset (Fin n))).product S).filter
    (fun t => @decide (Q t.1.1 t.1.2 t.2) (d t.1.1 t.1.2 t.2) = false)).card = 0
private abbrev scalar (i : ℕ) :=
  let D := scale i
  let X := primes i
  let z := cutoff i
  let H := horizon i
  let e := exponent i
  let K := 3*(∏ f∈X,f)
  2 ≤ e ∧ 2 ≤ H ∧ ((D:ℚ)/(K:ℕ))/2 ≤ 1 ∧
  2/((H:ℚ)-1) ≤ rate i ∧ (∀ f∈X, 2/((H:ℚ)-1) ≤ cost i f) ∧
  (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ)+8/(3*((2:ℚ)^e-2))+
  ((0:ℚ)*rate i+∑f∈X,cost i f)<1-((D:ℚ)/(K:ℕ))/2-1/(2:ℚ)^100
private abbrev mersenne (i : ℕ) := ∀ k : Fin (exponent i), let q:=2^k.val-1
  q<cutoff i ∨ q∈({23,137,547}:Finset ℕ) ∨ composite (ds i) q = true
private abbrev special (i : ℕ) (_ : Fin 1) (j : Fin 2) (U : Finset ℕ) :=
  let q:=v 1 j U
  1≤j.val → min (lower i+1) (cutoff i) ≤ q → q ≤ max (cutoff i-1) (horizon i) → q%2097152≠1
private abbrev price (i : ℕ) (k : Fin ((horizon i+1).log2+1)) (j : Fin 1) (U : Finset ℕ) :=
  let q:=v k j U
  1≤k.val → cutoff i ≤ q → q ≤ horizon i → j.val≠0 ∨ U.Nonempty →
  2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate i+∑f∈U,cost i f ∨ composite (ds i) q = true
private abbrev edge (i : ℕ) (k : Fin ((cutoff i+1).log2+1)) (j : Fin 1) (U : Finset ℕ) :=
  let y:=v k j U
  1≤k.val → lower i < y → y < cutoff i → y∉({23,137,547}:Finset ℕ) →
  (y,0-j.val,scale i*2^k.val,insert y (primes i \ U)) ∈ successors i ∨ composite (ds i) y = true
private abbrev dspecial := fun i k j U => (inferInstance : Decidable (special i k j U))
namespace Doubling

/-- Test the consecutive powers of two while their products stay within the inclusive bound. -/
def scan (upper : Nat) (test : Nat → Nat → Bool) : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | remaining + 1, k, product =>
    if product ≤ upper then
      test k (product - 1) && scan upper test remaining (k + 1) (2 * product)
    else true

private theorem seed_le (seed d : Nat) : seed ≤ 2^d * seed := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.pow_succ, Nat.mul_assoc]
    exact Nat.le_trans ih (Nat.mul_le_mul_left _ (show seed ≤ 2 * seed by omega))

/-- Every in-range candidate seen by the bounded-power statement passed its concrete check. -/
theorem sound (upper : Nat) (test : Nat → Nat → Bool)
    {fuel start seed d : Nat} (passed : scan upper test fuel start seed = true)
    (within : d < fuel) (bounded : 2^d * seed ≤ upper) :
    test (start + d) (2^d * seed - 1) = true := by
  induction fuel generalizing start seed d with
  | zero => omega
  | succ fuel ih =>
    have active : seed ≤ upper := Nat.le_trans (seed_le seed d) bounded
    obtain ⟨here,rest⟩ : test start (seed - 1) = true ∧
        scan upper test fuel (start + 1) (2 * seed) = true := by
      simpa only [scan, if_pos active, Bool.and_eq_true] using passed
    cases d with
    | zero => simpa using here
    | succ d =>
      have productEq : 2^(d+1) * seed = 2^d * (2 * seed) := by
        rw [Nat.pow_succ, Nat.mul_assoc]
      have child := ih (start := start + 1) (seed := 2 * seed) (d := d) rest
        (by omega) (productEq ▸ bounded)
      rw [productEq]
      have indexEq : start + (d + 1) = start + 1 + d := by omega
      rw [indexEq]
      exact child

/-- Start at k=1. The first accepted product is 2b and the original value is 2^k b−1. -/
theorem sound_from_one (upper : Nat) (test : Nat → Nat → Bool) {fuel b k : Nat}
    (passed : scan upper test fuel 1 (2*b) = true) (positive : 1 ≤ k)
    (within : k < fuel + 1) (bounded : 2^k * b ≤ upper) :
    test k (2^k*b - 1) = true := by
  obtain ⟨d,rfl⟩ : ∃ d, k = d+1 := ⟨k-1, by omega⟩
  have productEq : 2^(d+1) * b = 2^d * (2*b) := by rw [Nat.pow_succ,Nat.mul_assoc]
  have checked := sound upper test (start := 1) (seed := 2*b) (d := d)
    passed (by omega) (productEq ▸ bounded)
  simpa only [productEq, Nat.add_comm 1 d] using checked

end Doubling

namespace SubsetCore

def product : List Nat → Nat
  | [] => 1
  | f :: fs => f * product fs

/-- A subset whose multiplicative weight is above the bound has no admissible positive extension. -/
def scan (upper : Nat) (test : Nat → List Nat → Bool) : List Nat → Nat → List Nat → Bool
  | [], seed, chosen => if seed ≤ upper then test seed chosen else true
  | f :: fs, seed, chosen =>
    if seed ≤ upper then
      scan upper test fs seed chosen && scan upper test fs (seed * f) (f :: chosen)
    else true

theorem sound (upper : Nat) (test : Nat → List Nat → Bool) {ys xs : List Nat}
    (sub : ys.Sublist xs) (seed : Nat) (chosen : List Nat) (pos : 0 < product ys)
    (bounded : seed * product ys ≤ upper) (ran : scan upper test xs seed chosen = true) :
    test (seed * product ys) (ys.reverse ++ chosen) = true := by
  induction sub generalizing seed chosen with
  | slnil =>
    have bound : seed ≤ upper := by simpa [product] using bounded
    simpa [scan,bound,product] using ran
  | cons f sub ih =>
    have base : seed ≤ upper := Nat.le_trans (Nat.le_mul_of_pos_right _ pos) bounded
    have both := (Bool.and_eq_true_iff.mp (by simpa only [scan,if_pos base] using ran))
    exact ih seed chosen pos bounded both.1
  | @cons_cons tail xs f sub ih =>
    have base : seed ≤ upper := Nat.le_trans (Nat.le_mul_of_pos_right _ pos) bounded
    have each := (Bool.and_eq_true_iff.mp (by simpa only [scan,if_pos base] using ran))
    have positive : 0 < product tail := by
      cases h : product tail with
      | zero => simp [product,h] at pos
      | succ n => exact Nat.zero_lt_succ _
    have next : (seed*f)*product tail ≤ upper := by simpa [Nat.mul_assoc,product] using bounded
    have hit := ih (seed*f) (f :: chosen) positive next each.2
    simpa [product,Nat.mul_assoc,List.reverse_cons,List.append_assoc] using hit

end SubsetCore
private theorem product_factors (xs : List ℕ) (unique : xs.Nodup) :
    (∏ f ∈ xs.toFinset, f) = SubsetCore.product xs := by
  induction xs with
  | nil => simp [SubsetCore.product]
  | cons f fs ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp unique
    have notMem : f ∉ fs.toFinset := fun member => fresh (List.mem_toFinset.mp member)
    rw [List.toFinset_cons,Finset.prod_insert notMem,SubsetCore.product,ih rest]

private theorem covered_scan (upper : ℕ) (test : ℕ → Finset ℕ → Bool) (xs : List ℕ)
    (unique : xs.Nodup) (seed : ℕ) (U : Finset ℕ) (covered : U ⊆ xs.toFinset)
    (positive : 0 < ∏ f∈U,f) (bounded : seed*(∏ f∈U,f) ≤ upper)
    (passed : SubsetCore.scan upper (fun n ys => test n ys.toFinset) xs seed [] = true) :
    test (seed*(∏ f∈U,f)) U = true := by
  let ys := xs.filter (fun f => decide (f ∈ U))
  have eqSet : ys.toFinset = U := by
    ext a
    constructor
    · intro member
      exact of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp member)).2
    · intro member
      exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_toFinset.mp (covered member),decide_eq_true member⟩)
  have sub : ys.Sublist xs := List.filter_sublist
  have same : SubsetCore.product ys = ∏ f∈U,f := by
    rw [← product_factors ys (sub.nodup unique),eqSet]
  have reached := SubsetCore.sound upper (fun n zs => test n zs.toFinset) sub seed []
    (same.symm ▸ positive) (same.symm ▸ bounded) passed
  simpa only [same,List.append_nil,List.toFinset_reverse,eqSet] using reached

private abbrev priceProbe (i : ℕ) (_ : ℕ) (j : Fin 1) (U : Finset ℕ) (q : ℕ) : Bool :=
  decide (cutoff i ≤ q → j.val≠0 ∨ U.Nonempty →
    2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate i+∑ f∈U,cost i f ∨ composite (ds i) q = true)

private abbrev edgeProbe (i k : ℕ) (j : Fin 1) (U : Finset ℕ) (y : ℕ) : Bool :=
  decide (lower i < y → y∉({23,137,547} : Finset ℕ) →
    (y,0-j.val,scale i*2^k,insert y (primes i \ U)) ∈ successors i ∨ composite (ds i) y = true)

private def scanFlags (i : ℕ) := (factors i).Nodup ∧ 0 ∉ primes i

private def priceScan (i : ℕ) : Bool :=
  SubsetCore.scan (horizon i+1)
    (fun seed xs => Doubling.scan (horizon i+1) (fun k q => priceProbe i k 0 xs.toFinset q)
      ((horizon i+1).log2+1) 1 seed) (factors i) 2 []

private def edgeScan (i : ℕ) : Bool :=
  SubsetCore.scan (cutoff i)
    (fun seed xs => Doubling.scan (cutoff i) (fun k q => edgeProbe i k 0 xs.toFinset q)
      ((cutoff i+1).log2+1) 1 seed) (factors i) 2 []

private def specialScan (i : ℕ) : Bool :=
  SubsetCore.scan (max (cutoff i-1) (horizon i)+1)
    (fun seed _ => decide (min (lower i+1) (cutoff i) ≤ seed-1 → (seed-1)%2097152 ≠ 1))
    (factors i) 6 []

private theorem positiveSubset {U X : Finset ℕ} (nz : 0 ∉ X) (inside : U ⊆ X) :
    0 < ∏ f∈U,f := by
  apply Finset.prod_pos
  intro a h
  exact Nat.pos_of_ne_zero (fun e => nz (e ▸ inside h))

private theorem subsetEntry (i upper fuel : ℕ) (test : ℕ → Fin 1 → Finset ℕ → ℕ → Bool)
    (flags : scanFlags i)
    (passed : SubsetCore.scan upper (fun seed xs => Doubling.scan upper
      (fun k y => test k 0 xs.toFinset y) fuel 1 seed) (factors i) 2 [] = true)
    (k : Fin fuel) (j : Fin 1) (U : Finset ℕ) (member : U ∈ (primes i).powerset)
    (positive : 1 ≤ k.val) (bounded : 2^k.val*(3^j.val*(∏ f∈U,f)) ≤ upper) :
    test k.val j U (v k j U) = true := by
  have zero : j = 0 := Fin.ext (by have h := j.isLt; change j.val = 0; omega)
  subst j
  have bound : 2^k.val*(∏ f∈U,f) ≤ upper := by simpa using bounded
  obtain ⟨d,eq⟩ : ∃ d, k.val = d+1 := ⟨k.val-1,by omega⟩
  have two : 2 ≤ 2^k.val := by
    rw [eq,Nat.pow_succ]
    have pow : 0 < 2^d := Nat.pow_pos (by decide)
    omega
  have lo : 2*(∏ f∈U,f) ≤ upper := le_trans (Nat.mul_le_mul_right _ two) bound
  have seen := covered_scan upper (fun seed xs => Doubling.scan upper
    (fun k y => test k 0 xs y) fuel 1 seed) (factors i) flags.1 2 U
    (Finset.mem_powerset.mp member) (positiveSubset flags.2 (Finset.mem_powerset.mp member)) lo passed
  have actual := Doubling.sound_from_one upper (fun k y => test k 0 U y)
    (fuel := fuel) (k := k.val) seen positive (Nat.lt_trans k.isLt (Nat.lt_succ_self fuel)) bound
  simpa only [v,Fin.val_zero,Nat.pow_zero,Nat.mul_one] using actual

private theorem specials_ok (i : ℕ) (flags : scanFlags i) (passed : specialScan i = true) :
    ∀ k j U, U ∈ (primes i).powerset → special i k j U := by
  intro k j U member
  dsimp only [special]
  intro positive small large
  have one : j.val=1 := by have h := j.isLt; omega
  have ident : v 1 j U = 6*(∏ f∈U,f)-1 := by
    simp only [v,one,Nat.pow_one]; omega
  rw [ident] at small large ⊢
  have lim : 6*(∏ f∈U,f) ≤ max (cutoff i-1) (horizon i)+1 := by omega
  have checked := covered_scan _ (fun seed _ => decide
    (min (lower i+1) (cutoff i) ≤ seed-1 → (seed-1)%2097152 ≠ 1))
    (factors i) flags.1 6 U (Finset.mem_powerset.mp member)
    (positiveSubset flags.2 (Finset.mem_powerset.mp member)) lim passed
  exact (of_decide_eq_true checked) small

private theorem prices_ok (i : ℕ) (flags : scanFlags i) (checked : priceScan i = true) :
    ∀ k j U, U∈(primes i).powerset → price i k j U := by
  intro k j U hU
  dsimp only [price]
  intro hk hlo hhi used
  have bound : 2^k.val * (3^j.val*(∏ f∈U,f)) ≤ horizon i+1 := by
    dsimp only [v] at hhi
    rw [Nat.mul_assoc] at hhi
    omega
  have result := subsetEntry i _ _ (priceProbe i) flags checked k j U hU hk bound
  exact (of_decide_eq_true result) hlo used

private theorem edges_ok (i : ℕ) (flags : scanFlags i) (checked : edgeScan i = true) :
    ∀ k j U, U∈(primes i).powerset → edge i k j U := by
  intro k j U hU
  dsimp only [edge]
  intro hk hlo hhi exc
  have bound : 2^k.val * (3^j.val*(∏ f∈U,f)) ≤ cutoff i := by
    dsimp only [v] at hhi
    rw [Nat.mul_assoc] at hhi
    omega
  have result := subsetEntry i _ _ (edgeProbe i) flags checked k j U hU hk bound
  exact (of_decide_eq_true result) hlo exc

private abbrev ok (i : ℕ) : Prop :=
  0 < level i ∧ (∀ j∈kids i, j<i ∧ level j+1=level i) ∧
  (if cutoff i=0 then 2*(3*∏f∈primes i,f) ≤ scale i else
   scanFlags i ∧ scalar i ∧ mersenne i ∧ specialScan i=true ∧ priceScan i=true ∧ edgeScan i=true)
private abbrev dOk (i : ℕ) : Decidable (ok i) := by
  dsimp only [ok,scanFlags,scalar,mersenne]
  infer_instance
private theorem row {a : ℕ} (old : ∀ i<a, ok i)
    (checked : @decide (ok a) (dOk a) = true) : ∀ i<a+1, ok i := by
  intro i hi
  by_cases early : i<a
  · exact old i early
  · have same : i=a := by omega
    exact same.symm ▸ @of_decide_eq_true (ok a) (dOk a) checked
private theorem beginRows : ∀ i<0, ok i := by intro i hi; omega

private def certify (i : ℕ) (h : PLift (@decide (ok i) (dOk i) = true) := by
    constructor
    set_option maxRecDepth 131072 in
      set_option maxHeartbeats 100000000 in decide +kernel) : PLift (@decide (ok i) (dOk i) = true) := h

noncomputable section

private def c0 := certify 0
private def c1 := certify 1
private theorem rows2 : ∀ i<2, ok i :=
  row (row beginRows c0.down) c1.down

private abbrev attained (i : ℕ) := has (level i) (lower i) 0 (scale i) (primes i)
set_option maxRecDepth 131072 in
set_option maxHeartbeats 100000000 in
private theorem allRows : ∀ i, i<2 → attained i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i IH =>
    intro hi
    obtain ⟨positive,smaller,cert⟩ := rows2 i hi
    let l := level i-1
    have lv : l+1=level i := by dsimp only [l]; omega
    change has (level i) (lower i) 0 (scale i) (primes i)
    rw [←lv]
    by_cases terminal : cutoff i=0
    · rw [if_pos terminal] at cert
      exact extend (Or.inl cert)
    · rw [if_neg terminal] at cert
      obtain ⟨flags,sc,me,sp,pr,ed⟩ := cert
      apply checked l (lower i) 0 (scale i) (primes i) (cutoff i) (horizon i) (exponent i)
        (cost i) (rate i) (ds i) (successors i) sc me
        (specials_ok i flags sp)
        (prices_ok i flags pr)
        (edges_ok i flags ed)
      intro t ht
      have hm : t∈(kids i).map tuple := by simpa only [successors,List.mem_toFinset] using ht
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hm
      obtain ⟨sm,levelEq⟩ := smaller j hj
      have e : level j = l := by omega
      change has l (lower j) 0 (scale j) (primes j)
      rw [←e]
      exact IH j sm (by omega)


#print axioms covered_scan
#print axioms specials_ok
#print axioms prices_ok
#print axioms edges_ok
#print axioms allRows
end
end MathFleet.W406.Outer61Rows
