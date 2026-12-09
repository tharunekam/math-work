import ThreeIntegralClusters

namespace BealCM

def threeClusterDepth : WithTop ℚ := ((1/2:ℚ):WithTop ℚ)

private theorem at_three_from_shallow {K : Type*} [Field K] (v : AddValuation K (WithTop ℚ))
    (r : Fin 3 → K) (c : K) (hpair : ∀ i j, i≠j → v(r i-r j)=threeClusterDepth)
    (i : Fin 3) (hi : v(c-r i)<threeClusterDepth) (j : Fin 3) : v(c-r j)=v(c-r i) := by
  by_cases hij : i=j
  · rw [hij]
  · have h : v(c-r i)<v(r i-r j) := by rw [hpair i j hij]; exact hi
    rw [show c-r j=(c-r i)+(r i-r j) by ring,v.map_add_eq_of_lt_left h]

private theorem at_three_from_deep {K : Type*} [Field K] (v : AddValuation K (WithTop ℚ))
    (r : Fin 3 → K) (c : K) (hpair : ∀ i j, i≠j → v(r i-r j)=threeClusterDepth)
    (i : Fin 3) (hi : threeClusterDepth<v(c-r i)) (j : Fin 3) (hij : i≠j) :
    v(c-r j)=threeClusterDepth := by
  have h : v(r i-r j)<v(c-r i) := by rw [hpair i j hij]; exact hi
  rw [show c-r j=(c-r i)+(r i-r j) by ring,v.map_add_eq_of_lt_right h,hpair i j hij]

/-- When the three outside factors are units, the valuation of the sextic at
the centre equals this sum over the cubic cluster. This holds also if the
centre is itself a branch point. -/
theorem frey_value_at_cluster_centre {K : Type*} [Field K] (v : AddValuation K (WithTop ℚ))
    (r s : Fin 3 → K) (c a : K)
    (hfac : a=(∏ i, c-r i)*(∏ i, c-s i)) (hout : ∀ i, v(c-s i)=0) :
    v a=∑ i, v(c-r i) := by
  rw [hfac]
  simp [Fin.prod_univ_succ,Fin.sum_univ_succ,v.map_mul,hout]

/-- If the sextic has centre valuation one, every one of the three clustered
roots lies at depth one third from the centre. A degree divisible by three
is therefore necessary for a discrete-valued extension containing such a root. -/
theorem three_centre_wild_radius {K : Type*} [Field K] (v : AddValuation K (WithTop ℚ))
    (r : Fin 3 → K) (c : K) (hpair : ∀ i j, i≠j → v(r i-r j)=threeClusterDepth)
    (hv : ∑ i, v(c-r i)=1) : ∀ j, v(c-r j)=((1/3:ℚ):WithTop ℚ) := by
  have shallow : ∃ i, v(c-r i)<threeClusterDepth := by
    by_contra! hn
    have hl : (∑ _i : Fin 3, threeClusterDepth)≤∑ i, v(c-r i) :=
      Finset.sum_le_sum (fun j _ => hn j)
    rw [hv] at hl
    norm_num [Fin.sum_univ_succ,threeClusterDepth,← WithTop.coe_add] at hl
  obtain ⟨i,hi⟩ := shallow
  have hall := at_three_from_shallow v r c hpair i hi
  have ht : v(c-r i)≠⊤ := (lt_of_lt_of_le hi le_top).ne
  let d := (v(c-r i)).untop ht
  have hd : (d:WithTop ℚ)=v(c-r i) := WithTop.coe_untop _ _
  have hs : (∑ _j : Fin 3, v(c-r i))=1 := by simpa only [hall] using hv
  rw [← hd] at hs
  have hrat : d+(d+(d+0))=1 := by
    simpa only [Fin.sum_univ_succ,Fin.sum_univ_zero,← WithTop.coe_zero,
      ← WithTop.coe_one,← WithTop.coe_add,WithTop.coe_inj] using hs
  have hd' : d=1/3 := by linarith
  intro j
  rw [hall,← hd,hd']

/-- If the centre valuation is at least two, exactly one clustered root lies
in the closed depth-one disc; each other root is precisely at half depth. -/
theorem three_centre_tame_radius {K : Type*} [Field K] (v : AddValuation K (WithTop ℚ))
    (r : Fin 3 → K) (c : K) (hpair : ∀ i j, i≠j → v(r i-r j)=threeClusterDepth)
    (hv : 2≤∑ i, v(c-r i)) :
    ∃ i, 1≤v(c-r i) ∧ (∀ j, j≠i → v(c-r j)=threeClusterDepth) ∧
      (∀ j, 1≤v(c-r j) → j=i) := by
  have deep : ∃ i, threeClusterDepth<v(c-r i) := by
    by_contra! hn
    have hl : (∑ i, v(c-r i))≤∑ _i : Fin 3, threeClusterDepth :=
      Finset.sum_le_sum (fun j _ => hn j)
    have bad := hv.trans hl
    norm_num [Fin.sum_univ_succ,threeClusterDepth,← WithTop.coe_add] at bad
  obtain ⟨i,hi⟩ := deep
  have others (j : Fin 3) (hj : j≠i) : v(c-r j)=threeClusterDepth :=
    at_three_from_deep v r c hpair i hi j hj.symm
  have hs : (∑ j, v(c-r j))=v(c-r i)+1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    congr 1
    calc
      (∑ j ∈ (Finset.univ : Finset (Fin 3)).erase i, v(c-r j)) =
          ∑ _j ∈ (Finset.univ : Finset (Fin 3)).erase i, threeClusterDepth :=
        Finset.sum_congr rfl (fun j hj => others j (Finset.mem_erase.mp hj).1)
      _ = 1 := by
        rw [Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ i)]
        norm_num [threeClusterDepth,← WithTop.coe_nsmul,nsmul_eq_mul]
  have hbig : 1≤v(c-r i) := by
    by_contra! hl
    have ht : v(c-r i)≠⊤ := (lt_of_lt_of_le hl le_top).ne
    let d := (v(c-r i)).untop ht
    have hd : (d:WithTop ℚ)=v(c-r i) := WithTop.coe_untop _ _
    rw [hs,← hd] at hv
    rw [← hd] at hl
    have hrat : (2:ℚ)≤d+1 := by exact_mod_cast hv
    have hrat' : d<1 := by exact_mod_cast hl
    linarith
  refine ⟨i,hbig,others,?_⟩
  intro j hj
  by_contra hn
  rw [others j hn] at hj
  norm_num [threeClusterDepth] at hj

/-- In the tame-centre case the singled-out root is fixed by every
valuation-preserving permutation of the three roots that fixes the centre. -/
theorem three_centre_fixed_root {K G : Type*} [Field K] (v : AddValuation K (WithTop ℚ))
    (r : Fin 3 → K) (c : K) (hpair : ∀ i j, i≠j → v(r i-r j)=threeClusterDepth)
    (hv : 2≤∑ i, v(c-r i)) (perm : G → Equiv.Perm (Fin 3))
    (pres : ∀ g i, v(c-r (perm g i))=v(c-r i)) :
    ∃ i, 1≤v(c-r i) ∧ ∀ g, perm g i=i := by
  obtain ⟨i,hi,_,hu⟩ := three_centre_tame_radius v r c hpair hv
  exact ⟨i,hi,fun g => hu _ (by rwa [pres])⟩

/-- Integrality of the renormalized value of a depth-one-third root forces
three to divide the ramification index. -/
theorem three_divides_wild_index (e n : ℕ) (h : (n:ℚ)=(e:ℚ)*(1/3)) : 3∣e := by
  refine ⟨n,?_⟩
  have h' : (e:ℚ)=3*(n:ℚ) := by linarith
  exact_mod_cast h'

#print axioms frey_value_at_cluster_centre
#print axioms three_centre_wild_radius
#print axioms three_centre_tame_radius
#print axioms three_centre_fixed_root
#print axioms three_divides_wild_index
end BealCM
