import InitialTopRelations

/-! Private actual ridge incidences select coordinates in the physical old
top boundary, without an assumption on the number of top simplices. -/
namespace W112.InitialTopPeeling
open OMA.S_mo_364725 OMA.R_mo_364725_R2 W112.RelativeChains W112.InitialTopRelations

variable {m p : ℕ}

def oldTops (X : Family m) (v : Fin m) (p : ℕ) : Family m :=
  X.filter fun H => v∉H ∧ H.card=p+2

def extensions (F : Family m) (T : Face m) : Finset (Fin m) :=
  (Finset.univ\T).filter fun j => insert j T∈F

def Peelable (F A : Family m) : Prop :=
  ∀ G⊆F,G.Nonempty → ∃ T∈A,∃ j : Fin m,extensions G T={j}

private def Supported (F : Family m) (d : Face m → ℤ) : Prop :=
  ∀ H : Face m,d H≠0 → H∈F

private def Pivots (F W : Family m) : Prop :=
  (∀ f : Face m → ℤ,∃ d : Face m → ℤ,Supported F d ∧ ∀ T∈W,bd d T=f T) ∧
  (∀ d : Face m → ℤ,Supported F d → (∀ T∈W,bd d T=0) → ∀ H,d H=0)

private theorem private_value {F : Family m} {T : Face m} {j : Fin m}
    (pin : extensions F T={j}) {d : Face m → ℤ} (hd : Supported F d) :
    bd d T=sgn (insert j T) j*d (insert j T) := by
  classical
  have present : j∈extensions F T := by rw [pin]; exact Finset.mem_singleton_self _
  have inSum := (Finset.mem_filter.mp present).1
  unfold bd
  apply Finset.sum_eq_single j
  · intro a ha diff
    have zero : d (insert a T)=0 := by
      by_contra ne
      have hit : a∈extensions F T := Finset.mem_filter.mpr ⟨ha,hd _ ne⟩
      rw [pin] at hit
      exact diff (Finset.mem_singleton.mp hit)
    rw [zero,mul_zero]
  · exact fun h => (h inSum).elim

private theorem pivots_of_peeling (F A : Family m) (peel : Peelable F A) :
    ∃ W⊆A,Pivots F W := by
  classical
  by_cases filled : F.Nonempty
  · obtain ⟨T,ta,j,pin⟩ := peel F Finset.Subset.rfl filled
    have used : j∈extensions F T := by rw [pin]; exact Finset.mem_singleton_self _
    obtain ⟨jT,hF⟩ := Finset.mem_filter.mp used
    have off := (Finset.mem_sdiff.mp jT).2
    let H := insert j T
    let R := F.erase H
    have rest : R ⊆ F := Finset.erase_subset _ _
    have next : Peelable R A := fun G hG ne => peel G (hG.trans rest) ne
    obtain ⟨W,wa,surj,inj⟩ := pivots_of_peeling R A next
    have tailZero {d : Face m → ℤ} (hd : Supported R d) : d H=0 := by
      by_contra nz
      exact (Finset.mem_erase.mp (hd H nz)).1 rfl
    have onF {d : Face m → ℤ} (hd : Supported R d) : Supported F d := fun t ne => rest (hd _ ne)
    refine ⟨insert T W,Finset.insert_subset ta wa,?_,?_⟩
    · intro f
      let e : Face m → ℤ := fun t => if H=t then 1 else 0
      let k := sgn H j*f T
      obtain ⟨d,hd,fit⟩ := surj (fun t => f t-k*bd e t)
      let w : Face m → ℤ := fun t => d t+k*e t
      have hw : Supported F w := by
        intro t ne
        by_cases eq : H=t
        · exact eq ▸ hF
        · exact onF hd t (fun nil => ne (by simp [w,e,eq,nil]))
      refine ⟨w,hw,?_⟩
      intro s hit
      change bd (fun t => d t+k*e t) s=f s
      rw [bd_add_mul]
      rcases Finset.mem_insert.mp hit with eq | sw
      · subst s
        have empty : bd d T=0 := by rw [private_value pin (onF hd),tailZero hd,mul_zero]
        have unit : bd e T=sgn H j := bd_unit_insert T off
        rw [empty,unit,zero_add]
        change (sgn H j*f T)*sgn H j=f T
        calc
          _ = (sgn H j*sgn H j)*f T := by ring
          _ = _ := by rw [sgn_square,one_mul]
      · rw [fit s sw]
        ring
    · intro d hd zero
      have value := private_value pin hd
      rw [zero T (Finset.mem_insert_self _ _)] at value
      have empty : d H=0 := (mul_eq_zero.mp value.symm).resolve_left (sign_ne_zero _ _)
      have tail : Supported R d := fun t nt =>
        Finset.mem_erase.mpr ⟨fun th => nt (by rw [th]; exact empty),hd t nt⟩
      exact inj d tail (fun t wt => zero t (Finset.mem_insert_of_mem wt))
  · have empty : F=∅ := Finset.not_nonempty_iff_eq_empty.mp filled
    refine ⟨∅,Finset.empty_subset _,?_,?_⟩
    · exact fun _ => ⟨fun _ => 0,fun _ ne => (ne rfl).elim,fun _ no => (Finset.notMem_empty _ no).elim⟩
    · intro d hd _ t
      by_contra ne
      have hit := hd t ne
      rw [empty] at hit
      exact Finset.notMem_empty _ hit
termination_by F.card
decreasing_by
  change (F.erase (insert j T)).card<F.card
  rw [Finset.card_erase_of_mem hF]
  have pos := Finset.card_pos.mpr filled
  omega

/-- A private ridge in every remaining family of old top facets gives the
entire original completion on the same vertex set. -/
theorem registered_of_private_top_ridges {X : Family m} (v : Fin m) (hX : IsComplex X)
    (dimX : HasDim X (p+1)) (ac : Acyclic X)
    (peel : Peelable (oldTops X v p) (available X v p)) :
    ∃ Y : Family m,X⊆Y ∧ IsComplex Y ∧ HasDim Y (p+1) ∧ Acyclic Y ∧
      ∀ s : Face m,s.card=p+1 → s∈Y := by
  classical
  obtain ⟨W,wa,surj,inj⟩ := pivots_of_peeling _ _ peel
  apply registered_of_top_coordinates v hX dimX ac wa
  intro f
  obtain ⟨d,hd,fill⟩ := surj f
  have chain {u : Face m → ℤ} (hu : Supported (oldTops X v p) u) :
      IsChain X (p+1) u ∧ ∀ H,v∈H → u H=0 := by
    constructor
    · intro t ne
      obtain ⟨old,_,size⟩ := Finset.mem_filter.mp (hu t ne)
      exact ⟨old,size⟩
    · intro t vt
      by_contra ne
      exact (Finset.mem_filter.mp (hu t ne)).2.1 vt
  refine ⟨d,⟨chain hd,fill⟩,?_⟩
  rintro w ⟨⟨hw,off⟩,fit⟩
  let e : Face m → ℤ := fun t => w t+(-1)*d t
  have he : Supported (oldTops X v p) e := by
    intro t ne
    by_cases zero : w t=0
    · exact hd _ (fun nil => ne (by simp [e,zero,nil]))
    · obtain ⟨old,sz⟩ := hw _ zero
      exact Finset.mem_filter.mpr ⟨old,fun vt => zero (off t vt),sz⟩
  have flat (t : Face m) (tw : t∈W) : bd e t=0 := by
    change bd (fun s => w s+(-1)*d s) t=0
    rw [bd_add_mul,fit t tw,fill t tw]
    ring
  funext t
  have eq := inj e he flat t
  change w t+(-1)*d t=0 at eq
  omega

#print axioms W112.InitialTopPeeling.registered_of_private_top_ridges

private theorem sign_values (s : Face m) (j : Fin m) : sgn s j=1 ∨ sgn s j= -1 := by
  have sq := sgn_square s j
  have prod : (sgn s j-1)*(sgn s j+1)=0 := by nlinarith
  rcases mul_eq_zero.mp prod with h | h
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

private theorem extensions_mono {F G : Family m} (sub : G⊆F) (T : Face m) :
    extensions G T⊆extensions F T := by
  intro j h
  obtain ⟨old,hit⟩ := Finset.mem_filter.mp h
  exact Finset.mem_filter.mpr ⟨old,sub hit⟩

/-- Every original cyclic obstruction to peeling has an old retained ridge
meeting at least three of its top facets. -/
theorem peelable_of_top_degree_two {X : Family m} (v : Fin m) (hX : IsComplex X)
    (dimX : HasDim X (p+1)) (ac : Acyclic X)
    (two : ∀ T∈available X v p,(extensions (oldTops X v p) T).card≤2) :
    Peelable (oldTops X v p) (available X v p) := by
  classical
  intro G sub nonempty
  by_contra none
  let d : Face m → ℤ := fun s => if s∈G then 1 else 0
  have inG (t : Face m) (ne : d t≠0) : t∈G := by
    by_contra out
    exact ne (by simp [d,out])
  have hd : IsChain X (p+1) d := by
    intro t ne
    obtain ⟨old,_,size⟩ := Finset.mem_filter.mp (sub (inG t ne))
    exact ⟨old,size⟩
  have off (H : Face m) (hit : v∈H) : d H=0 := by
    by_contra ne
    exact (Finset.mem_filter.mp (sub (inG H ne))).2.1 hit
  have even (T : Face m) (ta : T∈available X v p) : (2:ℤ)∣bd d T := by
    have cap := (Finset.card_le_card (extensions_mono sub T)).trans (two T ta)
    have noOne : (extensions G T).card≠1 := fun h => none ⟨T,ta,Finset.card_eq_one.mp h⟩
    have sum : bd d T=∑ j∈extensions G T,sgn (insert j T) j := by
      unfold bd extensions
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hit : insert j T∈G <;> simp [d,hit]
    rw [sum]
    by_cases zero : extensions G T=∅
    · simp [zero]
    · have pos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr zero)
      obtain ⟨a,b,ne,pair⟩ := Finset.card_eq_two.mp (show (extensions G T).card=2 by omega)
      rw [pair,Finset.sum_pair ne]
      rcases sign_values (insert a T) a with ha | ha <;>
        rcases sign_values (insert b T) b with hb | hb <;> rw [ha,hb] <;> norm_num
  obtain ⟨H,hH⟩ := nonempty
  have contradiction := (top_coordinate_divisibility v hX dimX ac hd off 2 (by decide)).1 even H
  norm_num [d,hH] at contradiction

/-- The full registered conclusion for an arbitrary initial acyclic complex
where at most two original top facets occupy each actual ridge of the
marked deletion. -/
theorem registered_of_top_degree_two {X : Family m} (v : Fin m) (hX : IsComplex X)
    (dimX : HasDim X (p+1)) (ac : Acyclic X)
    (two : ∀ T∈available X v p,(extensions (oldTops X v p) T).card≤2) :
    ∃ Y : Family m,X⊆Y ∧ IsComplex Y ∧ HasDim Y (p+1) ∧ Acyclic Y ∧
      ∀ s : Face m,s.card=p+1 → s∈Y :=
  registered_of_private_top_ridges v hX dimX ac (peelable_of_top_degree_two v hX dimX ac two)

/-- Every acyclic complex with at most two old top facets at each ridge admits
the registered extension on the identical ground set, in any dimension. -/
theorem registered_if_ridges_have_degree_two {X : Family m} (hX : IsComplex X)
    (dimX : HasDim X (p+1)) (ac : Acyclic X)
    (two : ∀ T : Face m,T.card=p+1 → (extensions X T).card≤2) :
    ∃ Y : Family m,X⊆Y ∧ IsComplex Y ∧ HasDim Y (p+1) ∧ Acyclic Y ∧
      ∀ s : Face m,s.card=p+1 → s∈Y := by
  obtain ⟨H,_,size⟩ := dimX.1
  obtain ⟨v,_⟩ := Finset.card_pos.mp (show 0<H.card by omega)
  apply registered_of_top_degree_two v hX dimX ac
  intro T hit
  have deg := (Finset.mem_filter.mp hit).2.2.1
  exact (Finset.card_le_card (extensions_mono (Finset.filter_subset _ _ : oldTops X v p⊆X) T)).trans (two T deg)

#print axioms W112.InitialTopPeeling.peelable_of_top_degree_two
#print axioms W112.InitialTopPeeling.registered_of_top_degree_two
#print axioms W112.InitialTopPeeling.registered_if_ridges_have_degree_two

end W112.InitialTopPeeling
