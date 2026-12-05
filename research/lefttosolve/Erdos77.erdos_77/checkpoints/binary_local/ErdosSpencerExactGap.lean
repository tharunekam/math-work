import ErdosSpencerExactCount
import Mathlib.Analysis.Complex.Exponential

namespace Erdos77SpencerExact

def pairBound (n k : ℕ) := k.choose 2*(n-2).choose (k-2)

/-- Counting those k-sets that share exactly one pair gives the lower bound.
Charging each dependent k-set to each shared pair gives the upper bound. -/
theorem closed_sandwich {n k : ℕ} (hk : 2≤k) (hn : k≤n) :
    k.choose 2*(n-k).choose (k-2)≤closed n k ∧ closed n k≤pairBound n k :=by
  classical
  let U:=(Finset.univ : Finset (Fin n))
  let P:=U.powersetCard k
  obtain ⟨S,_,hs⟩:=Finset.exists_subset_card_eq (show k≤U.card by simpa [U] using hn)
  let F:=P.filter (fun T=>2≤(T∩S).card)
  have fine : F.card=closed n k:=closed_count S hs hk
  constructor
  · rw [←intersection_count S hs hk,←fine]
    apply Finset.card_le_card
    intro T ht
    obtain ⟨hT,eq⟩:=Finset.mem_filter.1 ht
    exact Finset.mem_filter.2 ⟨hT,eq.ge⟩
  · rw [←fine]
    have cover : F⊆(S.powersetCard 2).biUnion (fun e=>P.filter (e⊆·)) :=by
      intro T ht
      obtain ⟨hT,large⟩:=Finset.mem_filter.1 ht
      obtain ⟨e,sub,sz⟩:=Finset.exists_subset_card_eq large
      exact Finset.mem_biUnion.2 ⟨e,Finset.mem_powersetCard.2 ⟨sub.trans Finset.inter_subset_right,sz⟩,
        Finset.mem_filter.2 ⟨hT,sub.trans Finset.inter_subset_left⟩⟩
    refine (Finset.card_le_card cover).trans (Finset.card_biUnion_le.trans ?_)
    refine (Finset.sum_le_card_nsmul _ _ ((n-2).choose (k-2)) fun e he=>?_).trans ?_
    · have sz:=(Finset.mem_powersetCard.1 he).2
      have eq:=Finset.card_filter_powersetCard_subset e U k (Finset.subset_univ _) (show e.card≤k by omega)
      simpa [P,U,sz] using eq.le
    · simp [pairBound,hs]

/-- With any common bound B on the dependency count, passing the exact
criterion at n implies passing the pair-count criterion at n−(k−2). -/
theorem translate {n k B : ℕ} (hk : 2≤k) (hn : k≤n) (passes : closed n k≤B) :
    pairBound (n-(k-2)) k≤B :=by
  unfold pairBound
  rw [show n-(k-2)-2=n-k by omega]
  exact (closed_sandwich hk hn).1.trans passes

theorem cutoff_gap {n k B m : ℕ} (hk : 2≤k) (hn : k≤n) (passes : closed n k≤B)
    (maximal : ∀ x,pairBound x k≤B→x≤m) : n≤m+(k-2) :=by
  have h:=maximal _ (translate hk hn passes)
  omega

theorem square_le_half_power (k : ℕ) (hk : 32≤k) : k^2≤2^((k-1)/2) :=by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases small : k≤33
    · interval_cases k <;> decide
    let j:=k-2
    have hj : 32≤j:=by dsimp only [j];omega
    have jk : j+2=k :=by dsimp only [j];omega
    have old:=ih j (by omega) hj
    have poly : (j+2)^2≤2*j^2 :=by nlinarith [Nat.mul_le_mul_left j hj]
    have halves : (k-1)/2=(j-1)/2+1 :=by omega
    calc
      k^2=(j+2)^2 :=by rw [jk]
      _ ≤ 2*j^2 :=poly
      _ ≤ 2*2^((j-1)/2) :=Nat.mul_le_mul_left _ old
      _ = 2^((k-1)/2) :=by rw [halves,pow_succ]; exact Nat.mul_comm _ _

/-- A square number of vertices already passes the conservative integral
local-lemma test. This elementary lower comparison suffices for relative error. -/
theorem coarse_square {k : ℕ} (hk : 32≤k) :
    6*pairBound (k^2) k≤2^(k.choose 2) :=by
  have a:=Nat.choose_le_pow k 2
  have b:=Nat.choose_le_pow (k^2-2) (k-2)
  have b' : (k^2-2).choose (k-2)≤(k^2)^(k-2) :=
    b.trans (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
  have six : 6≤k^2:=by nlinarith
  have head : 6*k.choose 2≤(k^2)^2 :=by
    exact (Nat.mul_le_mul six a).trans_eq (pow_two _).symm
  have expo : ((k-1)/2)*k≤k.choose 2 :=by
    rw [Nat.choose_two_right,Nat.le_div_iff_mul_le (by decide)]
    calc
      (k-1)/2*k*2 = k*((k-1)/2*2) :=by ring
      _ ≤ _ :=Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
  calc
    6*pairBound (k^2) k=(6*k.choose 2)*(k^2-2).choose (k-2) :=by unfold pairBound;ring
    _ ≤ (k^2)^2*(k^2)^(k-2) :=Nat.mul_le_mul head b'
    _ = (k^2)^k :=by rw [←pow_add,show 2+(k-2)=k by omega]
    _ ≤ (2^((k-1)/2))^k :=Nat.pow_le_pow_left (square_le_half_power k hk) k
    _ = 2^(((k-1)/2)*k) :=(pow_mul _ _ _).symm
    _ ≤ _ :=Nat.pow_le_pow_right (by decide) expo

/-- For every exact-feasible n there is a pair-count-feasible m with
n≤m+k−2 and n/m≤1+1/k. Integer form avoids any rounding convention. -/
theorem relative_of_square {n k : ℕ} (hk : 2≤k) (hn : k≤n)
    (ok : ℕ→Prop) (down : ∀ {a b},a≤b→ok b→ok a)
    (square : ok (pairBound (k^2) k)) (pass : ok (closed n k)) :
    ∃ m,ok (pairBound m k) ∧ k^2≤m ∧ n≤m+(k-2) ∧ k*n≤(k+1)*m :=by
  let z:=n-(k-2)
  let m:=max (k^2) z
  have shift : ok (pairBound z k) :=down (translate hk hn (le_refl _)) pass
  have test : ok (pairBound m k) :=by
    by_cases h : k^2≤z
    · simpa only [m,max_eq_right h] using shift
    · simpa only [m,max_eq_left (Nat.le_of_not_ge h)] using square
  have sz : k^2≤m:=le_max_left _ _
  have gap : n≤m+(k-2) :=by
    have large : z≤m:=le_max_right _ _
    dsimp only [z] at large
    omega
  refine ⟨m,test,sz,gap,?_⟩
  calc
    k*n ≤ k*(m+(k-2)) :=Nat.mul_le_mul_left _ gap
    _ ≤ k*(m+k) :=Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.sub_le _ _) _)
    _ = k*m+k^2 :=by ring
    _ ≤ k*m+m :=Nat.add_le_add_left sz _
    _ = (k+1)*m :=by ring

theorem relative_gain {n k : ℕ} (hk : 32≤k) (hn : k≤n)
    (pass : 6*closed n k≤2^(k.choose 2)) :
    ∃ m,6*pairBound m k≤2^(k.choose 2) ∧ k^2≤m ∧ n≤m+(k-2) ∧ k*n≤(k+1)*m :=
  relative_of_square (by omega) hn (fun d=>6*d≤2^(k.choose 2))
    (fun h p=>(Nat.mul_le_mul_left 6 h).trans p) (coarse_square hk) pass

/-- The same finite relative gap for Sason's actual real-valued sufficient condition. -/
theorem relative_spencer {n k : ℕ} (hk : 32≤k) (hn : k≤n)
    (pass : 2*Real.exp 1*(closed n k:ℝ)≤2^(k.choose 2)) :
    ∃ m,2*Real.exp 1*(pairBound m k:ℝ)≤2^(k.choose 2) ∧
      k^2≤m ∧ n≤m+(k-2) ∧ k*n≤(k+1)*m :=by
  refine relative_of_square (by omega) hn (fun d=>2*Real.exp 1*(d:ℝ)≤2^(k.choose 2)) ?_ ?_ pass
  · intro a b h p
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (by positivity)).trans p
  · calc
      _ ≤ 6*(pairBound (k^2) k:ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith [Real.exp_one_lt_three]) (by positivity)
      _ ≤ _ :=by exact_mod_cast coarse_square hk

end Erdos77SpencerExact

#print axioms Erdos77SpencerExact.closed_sandwich
#print axioms Erdos77SpencerExact.translate
#print axioms Erdos77SpencerExact.cutoff_gap
#print axioms Erdos77SpencerExact.coarse_square
#print axioms Erdos77SpencerExact.relative_gain
#print axioms Erdos77SpencerExact.relative_of_square
#print axioms Erdos77SpencerExact.relative_spencer
#print axioms Erdos77SpencerExact.square_le_half_power
