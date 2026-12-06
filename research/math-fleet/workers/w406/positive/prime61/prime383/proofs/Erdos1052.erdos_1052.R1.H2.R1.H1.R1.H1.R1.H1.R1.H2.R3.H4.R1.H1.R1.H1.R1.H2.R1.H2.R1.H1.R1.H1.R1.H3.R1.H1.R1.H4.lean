import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Fin

/-! TheBarLab's finite recurrence at prime 1531 closes through 8 exact W114 price states.
W43 and W36 developed the initial search. The finite checks below verify the
tightened rational prices, proper composite factors and complete successor sets. -/

open Finset

set_option maxRecDepth 131072 in
set_option maxHeartbeats 100000000 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H4 := by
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
    change has 40 1531 0 281474976710656 {13,43,47,61,127,151,1531}
    have n369350 : has 37 3301 0 36028797018963968 {43,47,151,1951,3061,3301} := by
      refine checked 36 3301 0 36028797018963968 {43,47,151,1951,3061,3301} 3302 14660 13
        (fun f => ((if f=43 then 48 else if f=151 then 55 else if f=3061 then 43 else 18) : ℚ)/131072) (18/131072 : ℚ)
        [3,7,47,53] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n369349 : has 38 3061 0 18014398509481984 {13,43,47,127,151,1951,3061} := by
      refine checked 37 3061 0 18014398509481984 {13,43,47,127,151,1951,3061} 3302 11532 13
        (fun f => ((if f=43 then 48 else if f=151 then 55 else if f=3061 then 43 else 23) : ℚ)/131072) (23/131072 : ℚ)
        [3,5,17,47] {(3301,0,36028797018963968,{43,47,151,1951,3061,3301})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n369350
    have n369348 : has 39 1951 0 9007199254740992 {13,43,47,127,151,1531,1951} := by
      refine checked 38 1951 0 9007199254740992 {13,43,47,127,151,1531,1951} 3062 8135 13
        (fun f => ((if f=13 then 40 else if f=43 then 48 else if f=127 then 40 else if f=151 then 55 else 33) : ℚ)/131072) (33/131072 : ℚ)
        [3,7,17,23,31,47] {(3061,0,18014398509481984,{13,43,47,127,151,1951,3061})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n369349
    have n369347 : has 36 4831 0 73786976294838206464 {43,47,127,1663,1951,3061,4831} := by
      refine checked 35 4831 0 73786976294838206464 {43,47,127,1663,1951,3061,4831} 4832 712866 13
        (fun f => ((if f=43 then 12198 else if f=127 then 95 else if f=1951 then 4301 else if f=3061 then 10966 else if f=4831 then 6948 else 108) : ℚ)/33554432) (95/33554432 : ℚ)
        [3,5,7,11,17,43,53] ∅ (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro k j U hU
        dsimp only [v]
        intro hk hlo hhi hx
        omega
      · intro t member
        exact False.elim ((Finset.notMem_empty _) member)
    have n369346 : has 37 3061 0 2305843009213693952 {43,47,127,151,1663,1951,3061} := by
      refine checked 36 3061 0 2305843009213693952 {43,47,127,151,1663,1951,3061} 4832 20091 13
        (fun f => ((if f=43 then 96 else if f=1951 then 34 else if f=3061 then 86 else 27) : ℚ)/262144) (27/262144 : ℚ)
        [3,5,7,17,47,53] {(4831,0,73786976294838206464,{43,47,127,1663,1951,3061,4831})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n369347
    have n369345 : has 38 1951 0 1152921504606846976 {43,47,127,151,1531,1663,1951} := by
      refine checked 37 1951 0 1152921504606846976 {43,47,127,151,1531,1663,1951} 3062 13450 13
        (fun f => ((if f=43 then 12 else if f=151 then 14 else 5) : ℚ)/32768) (5/32768 : ℚ)
        [3,5,17,23,31,37,47,53] {(3061,0,2305843009213693952,{43,47,127,151,1663,1951,3061})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n369346
    have n369344 : has 39 1663 0 36028797018963968 {43,47,61,127,151,1531,1663} := by
      refine checked 38 1663 0 36028797018963968 {43,47,61,127,151,1531,1663} 1952 13124 13
        (fun f => ((if f=43 then 12 else if f=151 then 14 else if f=1531 then 22 else 5) : ℚ)/32768) (5/32768 : ℚ)
        [3,5,17,23,31,37,53] {(1951,0,1152921504606846976,{43,47,127,151,1531,1663,1951})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl
        exact n369345
    have n369343 : has 40 1531 0 281474976710656 {13,43,47,61,127,151,1531} := by
      refine checked 39 1531 0 281474976710656 {13,43,47,61,127,151,1531} 1952 6815 13
        (fun f => ((if f=43 then 24 else if f=151 then 28 else if f=1531 then 43 else 20) : ℚ)/65536) (20/65536 : ℚ)
        [3,5,7,17,23,31] {(1663,0,36028797018963968,{43,47,61,127,151,1531,1663}),(1951,0,9007199254740992,{13,43,47,127,151,1531,1951})} (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · refine fromFinite _ _ (fun k j U => ?_) ?_
        · infer_instance
        · decide +kernel
      · intro t member
        simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl | rfl
        · exact n369344
        · exact n369348
    exact n369343
