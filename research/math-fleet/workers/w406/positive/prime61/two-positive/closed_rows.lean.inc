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
    let atoms : Array ℕ := #[FACTORS]
    let divisors : Array ℕ := #[DIVISORS]
    let records : Array ℕ := #[RECORDS]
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
    WINDOWS
    let attained (i : ℕ) := has (level i) (lower i) 0 (scale i) (primes i)
    have allRows : ∀ i, i<ROWCOUNT → attained i := by
      intro i
      induction i using Nat.strong_induction_on with
      | h i IH =>
        intro hi
        obtain ⟨positive,smaller,cert⟩ := LAST i hi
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
    have h3 : has 42 113 0 8589934592 {43,47,61,103,113} := by
      have actual := allRows ROOT113 (by decide)
      change has 42 113 0 8589934592 ([43,47,61,103,113] : List ℕ).toFinset at actual
      have same : ([43,47,61,103,113] : List ℕ).toFinset = ({43,47,61,103,113} : Finset ℕ) := by decide
      exact same ▸ actual
    have h4 : has 42 191 0 274877906944 {19,43,47,61,103,191} := by
      have actual := allRows ROOT191 (by decide)
      change has 42 191 0 274877906944 ([19,43,47,61,103,191] : List ℕ).toFinset at actual
      have same : ([19,43,47,61,103,191] : List ℕ).toFinset = ({19,43,47,61,103,191} : Finset ℕ) := by decide
      exact same ▸ actual
