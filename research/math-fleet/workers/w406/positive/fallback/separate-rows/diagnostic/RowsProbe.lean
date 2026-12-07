import Mathlib

open Finset
namespace W406.RowDiagnostic

private abbrev v (k j : ℕ) (U : Finset ℕ) := 2^k*3^j*(∏f∈U,f)-1
private abbrev composite (ds : List ℕ) (q : ℕ) : Bool :=
  ds.any fun d => decide (1<d ∧ d<q ∧ q%d=0)

private def readNat (word : ℕ) : ℕ × ℕ := Id.run do
  let mut word := word
  let mut value := 0
  let mut power := 1
  for _ in [:32] do
    let byte := word % 256
    value := value + byte % 128 * power
    word := word / 256
    if byte < 128 then return (value, word)
    power := 128 * power
  return (value, word)
private def takeN (n word : ℕ) : List ℕ × ℕ := Id.run do
  let mut suffix := word
  let mut values : List ℕ := []
  for _ in [:n] do
    let r := readNat suffix
    values := r.1 :: values
    suffix := r.2
  return (values.reverse, suffix)
private def atoms : Array ℕ := #[13,19,43,61,71,103,113,127,151,191,257,283,383,487,607,823,1213,1951,4831,5503,8191,9661,12211,13183,15493,15583,16381,20983,24337,24421,26161,31231,36067,48673,48847,50263,52321,71881,97687,131071,144271,147073,154591,167863,210943,262111,283111,294751,335743,341863,390751,499711,524221,524287,566911,579583,699007,781567,994183,1048447,1048573,1132447,1163263,1176583,1236727,1397761,1685503,1983103,1994623,2096893,2358007,2473453,2795521,3348481,4194271,4425571,4600447,4636663,4716013,4716031,5350231,5469823,5591041,5947243,6230527,6433303,6647623,6749383,7589863,7995391,8645407,9059551,9233407,9432061,11184127,12766801,12867583,13393927,15990781,16777183,17290813,18466303,18824263,18864121,19633183,22368223,22368253,23752423,25010143,31981567,33292033,33548287,33554167,35077927,36238303,36803071,37224163,45083263,49451767,53179303,53995063,54001663,63963007,66572383,67108351,70155853,72555877,72564391,75456487,85104223,89456671,90166183,98903533,101803453,102598471,127926013,144953257,147730423,148897663,150912511,150912967,205881343,212716957,212762623,214059007,237465127,255311743,255850591,255852511,289905631,290257567,290258431,295460863,297758947,297793303,314128657,357826687,400162471,428605663,474943423,511701181,511705021,532610821,536866807,579811327,590938111,593492863,603651967,628257313,633335071,643230463,721329463,968328631,1073733343,1150563103,1186985983,1191032383,1191172963,1191178927,1204572097,1266520351,1372301311,1600649887,1914730897,2046820351,2130434143,2147477503,2147483647,2322060511,2322071551,2382060223,2533340287,2863132543,3176288287,3201302527,4084987903,4085219953,4260888607,4261412863,4710218167,4727500831,5065660993,5557263871,8522760703,8588877823,8979949183,9288242143,9658432327,10957255807,16340961631,16374560767,18066548671,18553962463,18576572407,18907603027,19316801407,21914511613,21914550271,23082543103,26352811207,27399536767,32679903103,36254254657,37107924991,37152968191,37815206053,37820006647,44957788423,74216112127,80416936063,87533700607,92341796863,120824005663,137437872127,217867264423,274842779647,274842779713,296863367167,324161491327,549686607871,704106179071,876785176543,35184094183423]
private def divisors : Array ℕ := #[3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,97,61,71,59,137,113,67,73,79,83,103,157,233,107,131,181,227,127,139,149,89,101,173,109,163,179,223,349,383,419,167,193,239,293,353,397,443,571,821,151,191,197,211,241,263,269,271,277,281,307,347,367,431,467,479,491,509,563,647,677,683,691,761,797,911,1013,1031,1109,1291,1381,1447,1483,1511,1721,2053,2731,2953,3529,5011,8171,199,229,251,283,311,317,331,337,389,401,449,457,463,487,523,547,569,587,599,617,619,641,643,709,733,743,809,811,859,863,877,881,887,919,937,941,947,967,971,991,1009,1033,1061,1091,1103,1123,1129,1151,1201,1213,1217,1249,1289,1367,1423,1429,1453,1531,1571,1607,1613,1709,1723,1831,1861,1979,2017,2069,2111,2129,2137,2213,2221,2251,2267,2297,2339,2351,2371,2383,2389,2393,2423,2441,2531,2609,3221,3257,3457,3467,3691,3931,4003,4133,4271,4283,4421,4517,4861,5023,5119,5197,5399,5417,5479,5507,5527,5647,5743,5821,5839,5927,6091,6361,6421,6571,6581,6607,6947,6967,7127,7129,7207,7213,7247,7253,8273,8563,8747,8887,8941,9007,9013,9241,9467,10289,10303,10333,10903,11173,11351,11593,11779,11863,11897,12421,12473,13297,13367,13963,14083,14251,14303,14447,15559,15901,17209,18457,18583,18593,18719,19571,19751,20333,20509,20681,20897,21407,22643,23747,24023,24821,25033,25097,25121,26777,26951,26993,27337,27617,28627,29023,31013,32869,33601,33773,34883,37223,39181,40699,45413,45821,45893,48121,48463,49627,50053,53281,53813,58147,67003,71081,78901,88747,95723,106213,134177,145177,179951,186469,186917,192617,227663,303469,361223,375931,376793,421559,479821,543637,616211,632447,684683,768983,794137,1195837,1676561,2198003,2700917,3623821,3751141,6035647,7264003]
set_option maxRecDepth 131072 in
set_option maxHeartbeats 100000000 in
private def records : Array ℕ := #[0x705040201000609000500018901f7100d2cd203e70a0908070503062d28,0x705020100053d000300018701f500100d29f803e70c090807050302073328,0x70403020100060000001b37000e0d148f03e7090706050302062a29,0x9070502010006110a03f6029900110d368e03e7080203050b052429,0x30107050201000504000b00000c0d0af203e7050403020805222a,0x8070502010006520001f2450000120d0197e20f9f08040302070f062c28,0x21081f24043823,0x760f08050403020100090000000000191301fb81a71fffff211e081f27054823,0x706020805040201000600000000151333cd801fffff1f081e21043724,0x23190f050403020100091200000000191301b9f5841fffff24081c1f27054823,0x9013c230504020100070000000014132d95a81fffff1f1c0824043724,0xa080205040201000500000000121121e99207ffff1e081c1f043625,
  0x230805030005000b01000017132de5f411fedf2403082127054023,0xc013c0905040301000700000400151317f6a911fedf21080324042f24,0xd0109040301000500000000141113acd507ffff1e030821042e25,0xe0b02190905040302010008000001b409da191165b3ff0398e11c08031e042d26,0x1f0f0705040201000802d10048000017110182989c02fca11c0805071f053526,0x100f0209050403020100070048048900058c181137a0d702fca1070305081c052c27,0x80504030201000700000d0000191301ccdb911fffff270818212c054a23,0x12010805040302010007000000000017134fe98b1fffff2118080527053f24,0x13010b0805040100063f00000017133e84a20cefff05081821042e25,0x14010b05040201000600000300131121d59a07ffff1808051c042d26,0x15012018150f0b04030201000a000000000014110ab89207ffff0b02050818052c27,0x2018150504030201000901900000070016111f80ae0398e11e08020b1f053526,
  0x1701201809040302010008000000003815110aaab80398e10b0203081e052c27,0x3c23050401000604004b001711298bef07ffff0b081b24043025,0x19010403020100050600000015110dbced07ffff1b080b1e042f26,0x1a010f040302010006001200000015110991ce04b1c90b0705081b052e27,0xb0703050813063227,0xb0702050811063027,0xb070205080d062e27,0x1f1b0d090807030201000a0000000000161f0a9fb6ff0a9fb6ff2517082b3c054d22,0x1f011f1b0d090807030201000a0000000000161f07ffffdf07ffffdf2b08172535054c23,0x20011f1b0d09080705030201000b00000000141f0a9fb6ff0a9fb6ff2517082b043924,0x270817252b054a23,0x2517081b273c065b22,
  0x1b130d090706030201000a01dc500000005c1f1f38a9ffd107ffffdf352517081b4a065f22,0x2423021f1b110d09080704030201000c0000000000071b1f0db1d5dd07ffffdf271b08172535065a23,0x2522021f1b0d09080504030201000b0000000002181f02a8efe601ffffdf2517081b27054724,0x2621023b1b08050403020100090000000017137383961fffff1b081725043625,0x805040100050000110b001a1302ffbeec1fffff2b07172731054c23,0x2801080706050403020100092c00003903bb001b130695d7b61fffff271708070b2b064924,0x2901060504030100060013000b0000171368fcab14eee71b0b07081727064625,0x2a27023b0807060504030201000a0000780bfa18e71c130afcebf50a9fb71708070b1b053526,0x1808171c043425,0x1b0d0908040201000800000030001b1f0cb286b40294e5a73c31170243055122,0x2d011b0d0908030201000800001000001a1f0594b7e30294e5a7180217313c054a23,0x2e011b0d0908030201000800000f35001a1f04a8e4f07984ff3117021835054924,
  0x2f011b0d0908030201000802000000181f018fbec57984ff18021731043625]
private def decode (i : ℕ) :=
  let (l,r) := readNat ((records[i]?).getD 0)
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
private def dspecial := fun i k j U => (inferInstance : Decidable (special i k j U))
private def dprice := fun i k j U => (inferInstance : Decidable (price i k j U))
private def dedge := fun i k j U => (inferInstance : Decidable (edge i k j U))
private abbrev ok (i : ℕ) : Prop :=
  0 < level i ∧ (∀ j∈kids i, j<i ∧ level j+1=level i) ∧
  (if cutoff i=0 then 2*(3*∏f∈primes i,f) ≤ scale i else
   scalar i ∧ mersenne i ∧
   finite (primes i).powerset (special i) (dspecial i) ∧
   finite (primes i).powerset (price i) (dprice i) ∧
   finite (primes i).powerset (edge i) (dedge i))
private def dOk (i : ℕ) : Decidable (ok i) := by
  dsimp only [ok,scalar,mersenne,finite]
  infer_instance

set_option maxRecDepth 131072
set_option maxHeartbeats 100000000

#print axioms readNat
#print axioms takeN
#print axioms decode
#print axioms dspecial
#print axioms dprice
#print axioms dedge
#print axioms dOk
#print dOk

/-- Decode the first original, priced, childless row. -/
theorem decoded_first : level 0 = 40 ∧ scale 0 = 2^45 ∧ cutoff 0 = 487 ∧ horizon 0 = 5714 ∧
    factors 0 = [61,103,127,151,191,257] ∧ ds 0 = [3,5,7,13,17,23] ∧ kids 0 = [] := by decide +kernel

theorem first_schedule : ∀ j∈kids 0, j<0 ∧ level j+1=level 0 := by decide +kernel
theorem first_scalars : scalar 0 := by decide +kernel
theorem first_mersenne : mersenne 0 := by decide +kernel
theorem first_congruences : finite (primes 0).powerset (special 0) (dspecial 0) := by decide +kernel
theorem first_prices : finite (primes 0).powerset (price 0) (dprice 0) := by decide +kernel
theorem first_edges : finite (primes 0).powerset (edge 0) (dedge 0) := by decide +kernel

theorem first_row : @decide (ok 0) (dOk 0) = true := by decide +kernel
theorem terminal_row : @decide (ok 6) (dOk 6) = true := by decide +kernel
theorem internal_row : @decide (ok 38) (dOk 38) = true := by decide +kernel

/-- Choose a branch using the actual computational decision for the guard. -/
private def branchDecision {c a b : Prop} (dc : Decidable c) (da : Decidable a)
    (db : Decidable b) : Decidable (@ite Prop c dc a b) := by
  cases dc with
  | isTrue _ => exact da
  | isFalse _ => exact db

private def splitOk (i : ℕ) : Decidable (ok i) := by
  letI {c a b : Prop} [dc : Decidable c] [da : Decidable a] [db : Decidable b] :
      Decidable (if c then a else b) := branchDecision dc da db
  dsimp only [ok,scalar,mersenne,finite]
  infer_instance

#print axioms splitOk
#print splitOk
theorem split_first : @decide (ok 0) (splitOk 0) = true := by decide +kernel
theorem split_terminal : @decide (ok 6) (splitOk 6) = true := by decide +kernel
theorem split_internal : @decide (ok 38) (splitOk 38) = true := by decide +kernel
end W406.RowDiagnostic
