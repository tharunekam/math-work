import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Fin
open Finset
set_option maxRecDepth 131072
set_option maxHeartbeats 100000000
theorem finiteForestPilot : True := by
    have fromFinite {m n : ℕ} (S : Finset (Finset ℕ))
        (P : Fin m → Fin n → Finset ℕ → Prop)
        (d : ∀ k j U, Decidable (P k j U))
        (empty : ((((Finset.univ : Finset (Fin m)).product
          (Finset.univ : Finset (Fin n))).product S).filter
            (fun t => @decide (P t.1.1 t.1.2 t.2) (d t.1.1 t.1.2 t.2) = false)).card = 0) :
        ∀ k j U, U ∈ S → P k j U := by
      intro k j U member
      haveI : Decidable (P k j U) := d k j U
      by_cases good : P k j U
      · exact good
      · have failed : @decide (P k j U) (d k j U) = false := by simp [good]
        have found : ((k,j),U) ∈ (((Finset.univ : Finset (Fin m)).product
            (Finset.univ : Finset (Fin n))).product S).filter
              (fun t => @decide (P t.1.1 t.1.2 t.2) (d t.1.1 t.1.2 t.2) = false) :=
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_univ _⟩,member⟩,failed⟩
        exact False.elim ((Nat.ne_of_gt (Finset.card_pos.mpr ⟨_,found⟩)) empty)
    let Family := ℕ → ℕ → ℕ → ℕ → Finset ℕ → Prop
    let v (k j : ℕ) (U : Finset ℕ) := 2^k*3^j*(∏f∈U,f)-1
    let step (W : Family) (l b c D : ℕ) (X : Finset ℕ) : Prop :=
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
    let valid (W : Family) : Prop :=
      (∀ b c D X, ¬W 0 b c D X) ∧ ∀ l b c D X, W (l+1) b c D X → step W l b c D X
    let has : Family := fun l b c D X => ∃ W : Family, W l b c D X ∧ valid W
    have transport {A B : Family}
        (inside : ∀ l b c D X, A l b c D X → B l b c D X)
        {l b c D : ℕ} {X : Finset ℕ} (h : step A l b c D X) : step B l b c D X := by
      rcases h with ht | ⟨z,H,e,cost,rate,he,hH,hD,hr,hc,hm,hs,hp,hb,edges⟩
      · exact Or.inl ht
      · refine Or.inr ⟨z,H,e,cost,rate,he,hH,hD,hr,hc,hm,hs,hp,hb,?_⟩
        intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hprime hx
        exact inside _ _ _ _ _ (edges k j U hU hk hlo hhi hprime hx)
    have unfoldWitness {l b c D : ℕ} {X : Finset ℕ}
        (h : has (l+1) b c D X) : step has l b c D X := by
      obtain ⟨W, hw, hclosed⟩ := h
      exact transport (fun _ _ _ _ _ ht => ⟨W, ht, hclosed⟩) (hclosed.2 l b c D X hw)
    have extend {l b c D : ℕ} {X : Finset ℕ} (row : step has l b c D X) :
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
    let composite (ds : List ℕ) (q : ℕ) : Bool :=
      ds.any fun d => decide (1<d ∧ d<q ∧ q%d=0)
    have soundFactor {ds : List ℕ} {q : ℕ} (h : composite ds q = true) : ¬q.Prime := by
      change (ds.any fun d => decide (1<d ∧ d<q ∧ q%d=0)) = true at h
      obtain ⟨d,_,hd⟩ := List.any_eq_true.mp h
      obtain ⟨big,small,divides⟩ : 1<d ∧ d<q ∧ q%d=0 := of_decide_eq_true hd
      intro prime
      have hdq : d ∣ q := Nat.dvd_of_mod_eq_zero divides
      rcases (Nat.dvd_prime prime).1 hdq with h | h <;> omega
    have checked (l b c D : ℕ) (X : Finset ℕ) (z H e : ℕ) (cost : ℕ → ℚ)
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
    let readNat (word : ℕ) : ℕ × ℕ := Id.run do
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
    let takeN (n word : ℕ) : List ℕ × ℕ := Id.run do
      let mut suffix := word
      let mut values : List ℕ := []
      for _ in [:n] do
        let r := readNat suffix
        values := r.1 :: values
        suffix := r.2
      return (values.reverse, suffix)
    let atoms : Array ℕ := #[19,43,47,61,103,113,127,191,487,607,751,823,1213,1951,5503,6007,8191,13183,15583,15607,16381,28927,42487,57853,77743,131071,154723,169951,210943,220123,249727,262111,283111,309823,401287,417271,499423,524221,524287,566911,679807,770047,802573,925663,1048447,1048573,1132447,1237441,1605151,1685503,1851391,1994623,2069503,2096893,2474881,2719231,2929603,2979583,3079627,3210301,3995647,4194271,4534471,6152191,6749383,7404211,7405303,8007631,9059551,10738303,12840391,12845383,13322431,14810623,16777183,18137887,18930577,18932503,19799071,21475231,25682407,29231743,32030527,33548287,33554167,33640447,39803551,40241407,45083263,47670871,49209343,49217527,51440671,53995063,54001663,63918661,63926143,66113041,67108351,67280893,72555877,72564391,79314943,79485463,90166183,90691087,98435053,98554111,102729631,102729727,108003121,127860223,144953257,145102897,145103071,150884287,158392447,159190783,165532273,174021823,203524417,205459327,205526143,233811463,236977723,236978047,255311743,255721471,289905631,290223511,290257567,290258431,301768573,302889247,302920063,348061243,381584383,400504843,411524551,473882113,511442941,529000447,529793023,536866807,635961343,721329463,762773503,823050751,947706373,947912191,948973567,1059456703,1059584671,1073733343,1160894047,1174873087,1211556991,1271767423,1273713631,1324258183,1392174583,1442576383,1525360783,1525492417,1574961151,1576865791,1730380543,1870491703,1895821783,2045763583,2147205121,2147477503,2147483647,2322060511,2322071551,2423360383,2543525143,2550366463,2748824191,2885156863,3292196407,3418284031,3730683391,4084987903,4091543551,4232003497,4644143017,5068562431,5087040583,5094766591,5095030783,5497648297,6298784017,6408105007,6921496963,7583297503,8182546303,8462457361,8475653623,8588877823,8834741023,10137124861,10189533181,10301800447,11137974271,11539174663,11540610727,12597568033,13149392383,13822725247,16366108543,16366174207,16928014303,17675246737,18576572407,19386883063,20276086783,20376420223,20603600383,23082543103,26337571327,27645450493,32679903103,32732348413,38626377343,50459705311,55286443543,55297597951,67805228983,68718952447,92341796863,100919410621,102529240063,137422045183,201595027327,210376876231,261858787327,274842779647,329657614303,436549450951,441843891487,485331041791,565607895583,601535008831,873098901901,884583096703,1047435149311,1099374264577,1099503239167,1536118882303,1683669750271,1767365082577,3224977224991,3224983568383,4183027597183,4198305360511,35184094183423]
    let divisors : Array ℕ := #[3,5,7,11,13,17,19,23,29,31,37,43,41,53,59,47,67,73,97,71,103,61,109,113,83,89,131,149,167,79,137,151,127,139,193,199,223,281,101,191,233,263,317,677,107,157,181,239,277,311,347,349,379,457,479,163,179,229,269,271,409,419,431,607,643,683,211,241,293,307,313,331,373,389,401,421,487,503,509,641,691,709,761,821,887,911,1381,1447,1493,1531,1607,2843,3109,3607,8293,173,197,227,251,337,353,359,367,397,433,449,463,467,491,521,541,557,569,571,577,593,599,613,617,631,647,653,659,719,727,739,757,773,787,809,811,853,857,863,877,881,967,977,983,997,1009,1013,1051,1061,1091,1093,1109,1117,1171,1181,1201,1213,1217,1259,1283,1289,1297,1423,1429,1459,1483,1487,1511,1523,1553,1571,1619,1733,1873,1879,1889,1913,1931,1949,2017,2081,2137,2213,2221,2273,2297,2339,2351,2411,2441,2447,2531,2579,2609,2647,2659,2687,2927,2953,2957,3163,3209,3257,3259,3299,3313,3361,3433,3637,3643,3659,3761,3907,3917,3989,4019,4093,4211,4271,4363,4373,4547,4591,4603,4733,4787,5087,5147,5153,5197,5333,5431,5483,5527,5573,5647,5779,5839,6091,6229,6337,6343,6361,6571,6679,6947,7127,7243,7247,7253,7417,7489,7577,7793,7817,7867,8273,8377,8563,8731,8807,8941,9137,9241,9439,9463,9619,10271,10861,11593,11779,12197,12263,12823,13367,13477,14561,14593,14753,15511,16633,16661,16963,17209,17957,18521,18583,18719,19571,20693,20897,21407,22031,23039,23357,23447,24121,24767,25097,25667,26627,27017,27617,28627,32141,32843,33023,33343,33601,33773,34847,37657,37831,40699,40763,47123,55823,57131,57467,58099,65141,67829,69463,73523,74933,76961,77261,79559,83207,88747,91199,91921,99089,100673,111919,116273,118799,119297,136777,149867,164677,177907,179951,188311,245821,264553,303469,308813,316051,361223,470933,482717,548243,559201,768983,974167,1065343,2198003,2893019,4783399,7297253,12212327,23107649]
    let records : Array ℕ := #[0xc0a05020100060409040200100d3f86843fff050403010f052828,0xa0503010b052828,0xf04050e13053725,0xf0d050e11053b25]
    let decode (i : ℕ) :=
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
    let level (i : ℕ) : ℕ := (decode i).1
    let scale (i : ℕ) : ℕ := (decode i).2.1
    let factors (i : ℕ) : List ℕ := (decode i).2.2.1
    let lower (i : ℕ) : ℕ := (factors i).foldl max 0
    let primes (i : ℕ) : Finset ℕ := (factors i).toFinset
    let cutoff (i : ℕ) : ℕ := (decode i).2.2.2.1
    let horizon (i : ℕ) : ℕ := (decode i).2.2.2.2.1
    let exponent (i : ℕ) : ℕ := (decode i).2.2.2.2.2.1
    let denominator (i : ℕ) : ℕ := (decode i).2.2.2.2.2.2.1
    let rate (i : ℕ) : ℚ := ((decode i).2.2.2.2.2.2.2.1:ℚ)/(denominator i)
    let cost (i f : ℕ) : ℚ :=
      let ds := (decode i).2.2.2.2.2.2.2.2.1
      let found := ((factors i).zip ds).find? (fun p => p.1 == f)
      (((found.map Prod.snd).getD 0 : ℕ):ℚ)/(denominator i)
    let ds (i : ℕ) : List ℕ := (decode i).2.2.2.2.2.2.2.2.2.1
    let kids (i : ℕ) : List ℕ := (decode i).2.2.2.2.2.2.2.2.2.2
    let tuple (i : ℕ) : ℕ × ℕ × ℕ × Finset ℕ := (lower i,0,scale i,primes i)
    let successors (i : ℕ) := ((kids i).map tuple).toFinset
    let finite {m n : ℕ} (S : Finset (Finset ℕ))
        (Q : Fin m → Fin n → Finset ℕ → Prop)
        (d : ∀ k j U, Decidable (Q k j U)) :=
      (((((Finset.univ : Finset (Fin m)).product (Finset.univ : Finset (Fin n))).product S).filter
        (fun t => @decide (Q t.1.1 t.1.2 t.2) (d t.1.1 t.1.2 t.2) = false)).card = 0
    let scalar (i : ℕ) :=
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
    let mersenne (i : ℕ) := ∀ k : Fin (exponent i), let q:=2^k.val-1
      q<cutoff i ∨ q∈({23,137,547}:Finset ℕ) ∨ composite (ds i) q = true
    let special (i : ℕ) (_ : Fin 1) (j : Fin 2) (U : Finset ℕ) :=
      let q:=v 1 j U
      1≤j.val → min (lower i+1) (cutoff i) ≤ q → q ≤ max (cutoff i-1) (horizon i) → q%2097152≠1
    let price (i : ℕ) (k : Fin ((horizon i+1).log2+1)) (j : Fin 1) (U : Finset ℕ) :=
      let q:=v k j U
      1≤k.val → cutoff i ≤ q → q ≤ horizon i → j.val≠0 ∨ U.Nonempty →
      2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate i+∑f∈U,cost i f ∨ composite (ds i) q = true
    let edge (i : ℕ) (k : Fin ((cutoff i+1).log2+1)) (j : Fin 1) (U : Finset ℕ) :=
      let y:=v k j U
      1≤k.val → lower i < y → y < cutoff i → y∉({23,137,547}:Finset ℕ) →
      (y,0-j.val,scale i*2^k.val,insert y (primes i \ U)) ∈ successors i ∨ composite (ds i) y = true
    let dspecial := fun i k j U => (inferInstance : Decidable (special i k j U))
    let dprice := fun i k j U => (inferInstance : Decidable (price i k j U))
    let dedge := fun i k j U => (inferInstance : Decidable (edge i k j U))
    let ok (i : ℕ) : Prop :=
      0 < level i ∧ (∀ j∈kids i, j<i ∧ level j+1=level i) ∧
      (if cutoff i=0 then 2*(3*∏f∈primes i,f) ≤ scale i else
       scalar i ∧ mersenne i ∧
       finite (primes i).powerset (special i) (dspecial i) ∧
       finite (primes i).powerset (price i) (dprice i) ∧
       finite (primes i).powerset (edge i) (dedge i))
    let dOk (i : ℕ) : Decidable (ok i) := by
      dsimp only [ok,scalar,mersenne,finite]
      infer_instance
    have more {a n : ℕ} (first : ∀ i<a, ok i)
        (window : (List.range n).all (fun k => @decide (ok (a+k)) (dOk (a+k))) = true) :
        ∀ i<a+n, ok i := by
      intro i hi
      by_cases old : i<a
      · exact first i old
      · have off : i-a<n := by omega
        have yes := List.all_eq_true.mp window (i-a) (List.mem_range.mpr off)
        obtain equal : a+(i-a)=i := by omega
        exact equal ▸ @of_decide_eq_true (ok _) (dOk _) yes
    have beginRows : ∀ i<0, ok i := by intro i hi; omega
    have window1 := more (a:=0) (n:=4) beginRows (by decide +kernel)
    let attained (i : ℕ) := has (level i) (lower i) 0 (scale i) (primes i)
    have allRows : ∀ i, i<4 → attained i := by
      intro i
      induction i using Nat.strong_induction_on with
      | h i IH =>
        intro hi
        obtain ⟨positive,smaller,cert⟩ := window1 i hi
        let l := level i-1
        have lv : l+1=level i := by dsimp only [l]; omega
        change has (level i) (lower i) 0 (scale i) (primes i)
        rw [←lv]
        by_cases terminal : cutoff i=0
        · simp only [terminal,if_pos] at cert
          exact extend (Or.inl cert)
        · simp only [terminal,if_neg] at cert
          obtain ⟨sc,me,sp,pr,ed⟩ := cert
          apply checked l (lower i) 0 (scale i) (primes i) (cutoff i) (horizon i) (exponent i)
            (cost i) (rate i) (ds i) (successors i) sc me
            (fromFinite _ _ (dspecial i) sp)
            (fromFinite _ _ (dprice i) pr)
            (fromFinite _ _ (dedge i) ed)
          intro t ht
          have hm : t∈(kids i).map tuple := by simpa only [successors,List.mem_toFinset] using ht
          obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hm
          obtain ⟨sm,levelEq⟩ := smaller j hj
          have e : level j = l := by omega
          change has l (lower j) 0 (scale j) (primes j)
          rw [←e]
          exact IH j sm (by omega)
    have exampleRow := allRows 3 (by decide)
    trivial
