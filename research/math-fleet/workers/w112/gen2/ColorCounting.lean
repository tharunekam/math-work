import ColorQuotient

/-! A nonempty stopped, binary-independent layer cannot have at most two
unused vertices in its actual quotient palette. -/
namespace W112.ColorCounting
open W112.SecondWeight OMA.S_mo_364725 OMA.R_mo_364725_R2

private noncomputable def code {α β : Type*} (R : Finset β) (inc : α → β → Prop)
    [DecidableRel inc] (D : Finset α) : Finset β := by
  classical
  exact R.filter (fun y => (D.filter (fun x => inc x y)).card%2=1)

private theorem binary_card_le {α β : Type*} (E : Finset α) (R : Finset β) (inc : α → β → Prop)
    [DecidableRel inc] (witness : ∀ D : Finset α,D⊆E → D.Nonempty →
      ∃ y∈R,Odd ((D.filter (fun x => inc x y)).card)) : E.card≤R.card := by
  classical
  have inj : Set.InjOn (code R inc) (↑E.powerset : Set (Finset α)) := by
    intro A hA B hB eq
    by_contra ne
    let S := (A\B) ∪ (B\A)
    have se : S⊆E := by
      intro x hx
      rcases Finset.mem_union.mp hx with h | h
      · exact (Finset.mem_powerset.mp hA) (Finset.mem_sdiff.mp h).1
      · exact (Finset.mem_powerset.mp hB) (Finset.mem_sdiff.mp h).1
    have nonempty : S.Nonempty := by
      by_contra empty
      apply ne
      ext x
      constructor
      · intro ha
        by_contra hb
        exact empty ⟨x,Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ha,hb⟩)⟩
      · intro hb
        by_contra ha
        exact empty ⟨x,Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hb,ha⟩)⟩
    obtain ⟨y,yr,j,odd⟩ := witness S se nonempty
    let U := A.filter (fun x => inc x y)
    let V := B.filter (fun x => inc x y)
    have iff : U.card%2=1 ↔ V.card%2=1 := by
      have same : y∈code R inc A ↔ y∈code R inc B := by rw [eq]
      simpa [code,U,V,yr] using same
    have image : S.filter (fun x => inc x y)=(U\V)∪(V\U) := by
      ext x
      simp only [S,U,V,Finset.mem_filter,Finset.mem_union,Finset.mem_sdiff]
      tauto
    have dis : Disjoint (U\V) (V\U) := Finset.disjoint_left.mpr fun _ h g =>
      (Finset.mem_sdiff.mp h).2 (Finset.mem_sdiff.mp g).1
    have u := Finset.card_sdiff_add_card_inter U V
    have v := Finset.card_sdiff_add_card_inter V U
    rw [Finset.inter_comm V U] at v
    rw [image,Finset.card_union_of_disjoint dis] at odd
    omega
  have sub : E.powerset.image (code R inc)⊆R.powerset := by
    intro D hit
    obtain ⟨A,_,rfl⟩ := Finset.mem_image.mp hit
    exact Finset.mem_powerset.mpr (Finset.filter_subset _ _)
  have inequality := Finset.card_le_card sub
  rw [Finset.card_image_of_injOn inj,Finset.card_powerset,Finset.card_powerset] at inequality
  by_contra larger
  have strict := Nat.pow_lt_pow_right (by decide : 1<2) (show R.card<E.card by omega)
  omega

private theorem count_indicator {γ : Type*} (S : Finset γ) (p : γ → Prop) [DecidablePred p] :
    (S.filter p).card=∑ x∈S,if p x then 1 else 0 := by rw [←Finset.sum_filter]; simp

private theorem double_count {α β : Type*} (E : Finset α) (R : Finset β) (inc : α → β → Prop)
    [DecidableRel inc] :
    (∑ y∈R,(E.filter (fun x => inc x y)).card) = ∑ x∈E,(R.filter (inc x)).card := by
  classical
  calc
    _ = ∑ y∈R,∑ x∈E,if inc x y then 1 else 0 := Finset.sum_congr rfl (fun y _ => count_indicator E (fun x => inc x y))
    _ = ∑ x∈E,∑ y∈R,if inc x y then 1 else 0 := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl (fun x _ => (count_indicator R (inc x)).symm)

/-- Finite incidence proof for a board with at most p+2 vertices.
Independent columns would be too numerous for their coface parity vectors. -/
theorem impossible_two_exteriors {k p : ℕ} (B : Face k) (C : Family k)
    (small : B.card≤p+2) (degree : ∀ s∈C,s.card=p) (onBoard : ∀ s∈C,s⊆B)
    (occupied : C.Nonempty)
    (stops : ∀ T : Face k,T.card=p+1 → T⊆B → (C.filter (· ⊆ T)).Nonempty →
      2≤(C.filter (· ⊆ T)).card)
    (independent : ∀ D : Family k,D⊆C → D.Nonempty →
      ∃ T : Face k,T.card=p+1 ∧ T⊆B ∧ Odd ((D.filter (· ⊆ T)).card)) : False := by
  classical
  let R := (B.powersetCard (p+1)).filter (fun T => (C.filter (· ⊆ T)).Nonempty)
  have degR (s : Face k) (sc : s∈C) : (R.filter (s ⊆ ·)).card=B.card-p := by
    have sb := onBoard s sc
    have ds := degree s sc
    have eq : R.filter (s ⊆ ·)=(B\s).image (fun j => insert j s) := by
      ext T
      constructor
      · intro ht
        obtain ⟨tr,st⟩ := Finset.mem_filter.mp ht
        obtain ⟨tb,dt⟩ := Finset.mem_powersetCard.mp (Finset.mem_filter.mp tr).1
        have out : ¬T⊆s := by intro h; have := Finset.card_le_card h; omega
        obtain ⟨j,jt,js⟩ := Finset.not_subset.mp out
        have shape : insert j s=T := Finset.eq_of_subset_of_card_le (Finset.insert_subset jt st)
          (by rw [Finset.card_insert_of_notMem js,ds,dt])
        exact Finset.mem_image.mpr ⟨j,Finset.mem_sdiff.mpr ⟨tb jt,js⟩,shape⟩
      · intro ht
        obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ht
        obtain ⟨jb,js⟩ := Finset.mem_sdiff.mp hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
          ⟨Finset.insert_subset jb sb,by rw [Finset.card_insert_of_notMem js,ds]⟩,
          ⟨s,Finset.mem_filter.mpr ⟨sc,Finset.subset_insert _ _⟩⟩⟩,Finset.subset_insert _ _⟩
    have inj : Set.InjOn (fun j => insert j s) (↑(B\s) : Set (Fin k)) := by
      intro i hi j _ same
      change insert i s=insert j s at same
      have h : i∈insert j s := by rw [←same]; exact Finset.mem_insert_self _ _
      exact (Finset.mem_insert.mp h).resolve_right (Finset.mem_sdiff.mp hi).2
    rw [eq,Finset.card_image_of_injOn inj,Finset.card_sdiff_of_subset sb,ds]
  have total : 2*R.card≤(B.card-p)*C.card := calc
    2*R.card = ∑ _∈R,2 := by simp [Nat.mul_comm]
    _ ≤ ∑ T∈R,(C.filter (· ⊆ T)).card := by
      apply Finset.sum_le_sum
      intro T tr
      obtain ⟨tp,oc⟩ := Finset.mem_filter.mp tr
      obtain ⟨tb,dt⟩ := Finset.mem_powersetCard.mp tp
      exact stops _ dt tb oc
    _ = ∑ s∈C,(R.filter (s ⊆ ·)).card := double_count C R (· ⊆ ·)
    _ = _ := by
      rw [Finset.sum_congr rfl (fun s sc => degR s sc)]
      simp [Nat.mul_comm]
  have old (D : Family k) (sub : D⊆C) {T : Face k} (dt : T.card=p+1)
      (tb : T⊆B) (odd : Odd ((D.filter (· ⊆ T)).card)) : T∈R := by
    obtain ⟨j,eq⟩ := odd
    obtain ⟨s,hs⟩ := Finset.card_pos.mp (show 0<(D.filter (· ⊆ T)).card by omega)
    obtain ⟨sd,st⟩ := Finset.mem_filter.mp hs
    exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨tb,dt⟩,⟨s,Finset.mem_filter.mpr ⟨sub sd,st⟩⟩⟩
  have witness (D : Family k) (sub : D⊆C) (ne : D.Nonempty) :
      ∃ T∈R,Odd ((D.filter (· ⊆ T)).card) := by
    obtain ⟨T,dt,tb,odd⟩ := independent D sub ne
    exact ⟨T,old _ sub dt tb odd,odd⟩
  have cpos := Finset.card_pos.mpr occupied
  by_cases exactTwo : B.card=p+2
  · obtain ⟨r,rr,_⟩ := witness C Finset.Subset.rfl occupied
    have sharper : C.card≤(R.erase r).card := by
      apply binary_card_le C (R.erase r) (fun s T => s⊆T)
      intro D sub ne
      obtain ⟨T,dt,tb,odd⟩ := independent D sub ne
      by_cases eq : T=r
      · have outside : ¬B⊆T := by intro h; have := Finset.card_le_card h; omega
        obtain ⟨w,wb,wt⟩ := Finset.not_subset.mp outside
        have seed : T∈W112.oddCofaces p D := by
          obtain ⟨j,h⟩ := odd
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,dt,by rw [h]; omega⟩
        obtain ⟨Q,qodd,wq,qt⟩ := W112.oddNeighbor D (fun s sd => degree s (sub sd)) seed w wt
        obtain ⟨dq,hq⟩ := (Finset.mem_filter.mp qodd).2
        have pick : Odd ((D.filter (· ⊆ Q)).card) := ⟨(D.filter (· ⊆ Q)).card/2,by omega⟩
        have qb := qt.trans (Finset.insert_subset wb tb)
        have qr : Q≠r := fun h => wt ((h.trans eq.symm) ▸ wq)
        exact ⟨Q,Finset.mem_erase.mpr ⟨qr,old _ sub dq qb pick⟩,pick⟩
      · exact ⟨T,Finset.mem_erase.mpr ⟨eq,old _ sub dt tb odd⟩,odd⟩
    rw [Finset.card_erase_of_mem rr] at sharper
    rw [show B.card-p=2 by omega] at total
    omega
  · have bound := binary_card_le C R (fun s T => s⊆T) witness
    have lim : B.card-p≤1 := by omega
    have mult := Nat.mul_le_mul_right C.card lim
    omega

end W112.ColorCounting
