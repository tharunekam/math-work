import StoppingComponents

/-! Local incidence obstructions for the complete-lower-layer extension problem.
Every nonempty family of missing ridges has a physical coface of odd incidence.
A stopping family with such a coface forces disjoint cohorts at its exterior vertices. -/
namespace W112.StoppingIncidence
open OMA.S_mo_364725 OMA.R_mo_364725_R2 W112.SecondWeight W112.StoppingFamilies

def occupancy {m : ℕ} (C : Family m) (T : Face m) : ℕ :=
  (C.filter (· ⊆ T)).card

private theorem complement_layer {m p : ℕ} (C : Family m)
    (degrees : ∀ s ∈ C, s.card = p) :
    (Finset.univ.filter (fun face : Face m => face.card = p ∧ face ∉ Cᶜ)) = C := by
  classical
  ext s
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl, not_not]
  exact ⟨And.right, fun h => ⟨degrees s h,h⟩⟩

/-- On the original simplex, projection to any nonempty subfamily of missing
ridges has an odd physical column when all faces in the lower layer are present. -/
theorem odd_at_face {m p : ℕ} {X C : Family m} {e : Face m} (hp : 2 ≤ p)
    (ac : Acyclic X) (lower : ∀ s : Face m, s ⊆ e → s.card = p-1 → s∈X)
    (sub : C ⊆ missing X p) (he : e∈C) :
    ∃ T : Face m, T.card=p+1 ∧ Odd (occupancy C T) := by
  classical
  have degrees (s : Face m) (hs : s∈C) : s.card=p := (Finset.mem_filter.mp (sub hs)).2.1
  have size := degrees e he
  by_contra hno
  have hall (T : Face m) (dt : T.card=p+1) :
      Even (((Finset.univ.filter (fun face : Face m => face.card=p ∧ face∉Cᶜ)).filter (· ⊆ T)).card) := by
    rw [complement_layer C degrees]
    exact Nat.not_odd_iff_even.mp (fun ho => hno ⟨T,dt,ho⟩)
  let b : Face m → ℤ := fun s => if e=s then 1 else 0
  have chain : IsChain X (p-2) (bd b) := by
    intro t ht
    obtain ⟨inside,dt⟩ := bd_unit_support ht
    exact ⟨lower t inside (by omega),by omega⟩
  obtain ⟨d,hd,same⟩ := ac (p-2) (bd b) chain (bd_bd b)
  obtain ⟨a,_⟩ := Finset.card_pos.mp (show 0<e.card by omega)
  have dc (s : Face m) (h : d s≠0) : s.card=p := by
    have ds := (hd s h).2
    omega
  have bc (s : Face m) (h : b s≠0) : s.card=p := by
    by_contra ne
    have different : e≠s := fun eq => ne (eq ▸ size)
    exact h (by simp [b,different])
  have pair : (∑ t : Face m, (if a∉t ∧ insert a t∉Cᶜ then (1 : ZMod 2) else 0) * (bd d t : ZMod 2)) =
      ∑ t : Face m, (if a∉t ∧ insert a t∉Cᶜ then (1 : ZMod 2) else 0) * (bd b t : ZMod 2) := by
    apply Finset.sum_congr rfl
    intro t _
    rw [same]
  rw [evaluate_missing a hall d dc, evaluate_missing a hall b bc] at pair
  have left : (∑ s : Face m, if s∉Cᶜ then (d s : ZMod 2) else 0)=0 := by
    apply Finset.sum_eq_zero
    intro s _
    by_cases hs : s∈C
    · have zero : d s=0 := by
        by_contra h
        exact (Finset.mem_filter.mp (sub hs)).2.2 (hd s h).1
      simp [zero]
    · simp [hs]
  have right : (∑ s : Face m, if s∉Cᶜ then (b s : ZMod 2) else 0)=1 := by
    rw [Finset.sum_eq_single e]
    · simp [b,he]
    · intro t _ hte
      simp [b,hte.symm]
    · simp
  rw [left,right] at pair
  exact zero_ne_one pair


theorem odd_in_subfamily {m p : ℕ} {X C : Family m} (hp : 2 ≤ p)
    (ac : Acyclic X) (lower : ∀ s : Face m, s.card = p-1 → s∈X)
    (sub : C ⊆ missing X p) (nonempty : C.Nonempty) :
    ∃ T : Face m, T.card=p+1 ∧ Odd (occupancy C T) := by
  obtain ⟨e,he⟩ := nonempty
  exact odd_at_face hp ac (fun s _ ds => lower s ds) sub he

/-- The canonical three-density argument localizes to any stopping subfamily
of missing ridges. An odd coface of higher occupancy costs two further ridges. -/
theorem cost_without_star {m n : ℕ} {M : Family m} {T : Face m}
    (hn : 2 ≤ n) (hu : 2 ≤ m-n) (degrees : ∀ s ∈ M, s.card=n)
    (noStar : ∀ r : Face m, r.card=n-1 → ∃ v : Fin m, v∉r ∧ insert v r∉M)
    (stop : Stopping M) (hT : T.card=n+1) (ho : Odd (occupancy M T)) :
    3*(m-n) ≤ M.card ∧ (occupancy M T=3 ∨ 3*(m-n)+2 ≤ M.card) := by
  classical
  have hstop (s : Face m) (hs : s∈M) (v : Fin m) (off : v∉s) :
      ∃ t ∈ M, t ≠ s ∧ t ⊆ insert v s := by
    obtain ⟨t,ht,vt,ts⟩ := stop s hs v off
    exact ⟨t,ht,fun eq => off (eq ▸ vt),ts⟩
  let A := M.filter (· ⊆ T)
  let F := fun vertex : Fin m => (T.powersetCard (n-1)).filter (fun trace => insert vertex trace ∈ M)
  let P := ((M.filter (fun face => (face \ T).card = 2)).image (fun face => face \ T))
  let W := Tᶜ
  have hcard (s : Face m) (hs : s ∈ M) : s.card=n := degrees s hs
  have hwc : W.card = m-(n+1) := by simp [W,Finset.card_compl,hT]
  have hwne : W.Nonempty := Finset.card_pos.mp (by omega)
  have htally : A.card + (∑ w ∈ W, (F w).card) + P.card ≤ M.card := layer_tally hn hT hcard
  have hodd : Odd A.card := ho
  have hate : A.card ≠ 1 := by
    intro hone
    obtain ⟨s, hs⟩ := Finset.card_eq_one.mp hone
    have hsm : s ∈ A := hs ▸ Finset.mem_singleton_self s
    obtain ⟨hsM,hst⟩ := Finset.mem_filter.mp hsm
    have hsT : 0 < (T \ s).card := by rw [Finset.card_sdiff_of_subset hst,hT,hcard s hsM]; omega
    obtain ⟨w,hw⟩ := Finset.card_pos.mp hsT
    obtain ⟨hwt,hws⟩ := Finset.mem_sdiff.mp hw
    obtain ⟨t,htM,htne,hts⟩ := hstop s hsM w hws
    have htm : t ∈ A := Finset.mem_filter.mpr ⟨htM,hts.trans (Finset.insert_subset hwt hst)⟩
    exact htne (Finset.mem_singleton.mp (hs ▸ htm))
  have hcover (w : Fin m) (hw : w ∈ W) : A.card ≤ 2*(F w).card :=
    cover_count hn hcard hstop (Finset.mem_compl.mp hw) hT
  by_cases hthree : A.card=3
  · let Q := ((T.powersetCard (n-1)).filter (fun face => ((T.powersetCard n).filter (face ⊆ ·)) ⊆ A))
    have hQ : Q.card ≤ 3 := marked_card hn hT hthree
    have hmin (w : Fin m) (hw : w ∈ W) : 2 ≤ (F w).card := by have := hcover w hw; omega
    have hsmall (w : Fin m) (hw : w ∈ W) (hc : (F w).card=2) : F w ⊆ Q := by
      intro r hr
      have hpow := (Finset.mem_filter.mp hr).1
      exact Finset.mem_filter.mpr ⟨hpow, parents_selected hn hcard hstop (Finset.mem_compl.mp hw) hT hthree hc hr⟩
    have hnot (r : Finset (Fin m)) (hr : r ∈ Q) : ¬ ∀ w ∈ W, r ∈ F w := by
      intro hall
      obtain ⟨hpow,hpar⟩ := Finset.mem_filter.mp hr
      obtain ⟨hrt,hrc⟩ := Finset.mem_powersetCard.mp hpow
      obtain ⟨v,hvr,hyes⟩ := noStar r hrc
      by_cases hvt : v ∈ T
      · have hp : insert v r ∈ ((T.powersetCard n).filter (r ⊆ ·)) := Finset.mem_filter.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨Finset.insert_subset hvt hrt,
            by rw [Finset.card_insert_of_notMem hvr,hrc]; omega⟩, Finset.subset_insert _ _⟩
        have hmiss : insert v r ∈ M := (Finset.mem_filter.mp (hpar hp)).1
        exact hyes hmiss
      · have hchild := hall v (Finset.mem_compl.mpr hvt)
        have hmiss : insert v r ∈ M := (Finset.mem_filter.mp hchild).2
        exact hyes hmiss
    have hpair (v : Fin m) (hv : v ∈ W) (w : Fin m) (hw : w ∈ W) (hne : F v ≠ F w) : {v,w} ∈ P :=
      unlike_forces_pair hn hT hcard hstop (Finset.mem_compl.mp hv) (Finset.mem_compl.mp hw) hne
    have hcost := pattern_cost W F Q P hwne hQ hmin hsmall hnot hpair
    exact ⟨by omega,Or.inl hthree⟩
  · obtain ⟨k,hk⟩ := hodd
    have hfive : 5 ≤ A.card := by omega
    have hlarge (w : Fin m) (hw : w ∈ W) : 3 ≤ (F w).card := by have := hcover w hw; omega
    have hsum : 3*W.card ≤ ∑ w ∈ W, (F w).card := by
      simpa [Nat.nsmul_eq_mul,Nat.mul_comm] using Finset.sum_le_sum hlarge
    exact ⟨by omega,Or.inr (by omega)⟩

theorem cost_of_stopping_subfamily {m n : ℕ} {Y M : Family m} {T : Face m}
    (hn : 2 ≤ n) (hu : 2 ≤ m-n) (ha : Acyclic Y)
    (hl : ∀ s : Face m, s.card=n-1 → s∈Y) (sub : M ⊆ missing Y n)
    (stop : Stopping M) (hT : T.card=n+1) (ho : Odd (occupancy M T)) :
    3*(m-n) ≤ M.card ∧ (occupancy M T=3 ∨ 3*(m-n)+2 ≤ M.card) := by
  apply cost_without_star hn hu (fun _ hs => (Finset.mem_filter.mp (sub hs)).2.1) _ stop hT ho
  intro r dr
  obtain ⟨v,vr,yes⟩ := no_missing_star hn ha hl dr (by omega)
  exact ⟨v,vr,fun h => (Finset.mem_filter.mp (sub h)).2.2 yes⟩

/-- Every nonempty stopping subfamily in a complex with complete lower
layer requires at least three times the codimension, independently of all
other missing faces. Close to equality it contains a physical triple. -/
theorem stopping_obstruction {m n : ℕ} {Y C : Family m} (hn : 2 ≤ n)
    (hu : 2 ≤ m-n) (ha : Acyclic Y)
    (hl : ∀ s : Face m, s.card=n-1 → s∈Y)
    (sub : C ⊆ missing Y n) (stop : Stopping C) (nonempty : C.Nonempty) :
    3*(m-n) ≤ C.card ∧ ∃ T : Face m, T.card=n+1 ∧ Odd (occupancy C T) ∧
      (occupancy C T=3 ∨ 3*(m-n)+2 ≤ C.card) := by
  obtain ⟨T,dt,odd⟩ := odd_in_subfamily hn ha hl sub nonempty
  obtain ⟨cost,sharp⟩ := cost_of_stopping_subfamily hn hu ha hl sub stop dt odd
  exact ⟨cost,T,dt,odd,sharp⟩


/-- The registered conclusion under separate three-density bounds on the
isolated initial blocks. Blocks up through 3k+1 are also allowed when they
contain no stopping subfamily with precisely three facets in a coface. -/
theorem extend_of_local_costs {m n : ℕ} {X : Family m} (hn : 2 ≤ n)
    (hu : 2 ≤ m-n) (hX : IsComplex X) (hd : HasDim X n) (ha : Acyclic X)
    (lower : ∀ s : Face m, s.card=n-1 → s∈X)
    (blocks : ∀ e∈missing X n, ∃ C : Family m, e∈C ∧
      W112.StoppingComponents.Isolated C X n ∧
      (C.card < 3*(m-n) ∨ (C.card ≤ 3*(m-n)+1 ∧
        ∀ D : Family m, D ⊆ C → D.Nonempty → Stopping D →
          ∀ T : Face m, T.card=n+1 → occupancy D T≠3))) :
    ∃ Y : Family m, X ⊆ Y ∧ IsComplex Y ∧ HasDim Y n ∧ Acyclic Y ∧
      ∀ e : Face m, e.card=n → e∈Y := by
  classical
  let F := Finset.univ.filter (fun Y : Family m => X ⊆ Y ∧ IsComplex Y ∧ HasDim Y n ∧ Acyclic Y)
  have start : X∈F := Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.Subset.rfl,hX,hd,ha⟩
  obtain ⟨Y,hy,best⟩ := Finset.exists_max_image F Finset.card ⟨X,start⟩
  obtain ⟨grow,hY,dy,ay⟩ := (Finset.mem_filter.mp hy).2
  have maximal (Z : Family m) (strict : Y ⊂ Z) (cz : IsComplex Z) (dz : HasDim Z n) (az : Acyclic Z) : False := by
    have hz : Z∈F := Finset.mem_filter.mpr ⟨Finset.mem_univ _,grow.trans (Finset.ssubset_iff_subset_ne.mp strict).1,cz,dz,az⟩
    exact (not_le_of_gt (Finset.card_lt_card strict)) (best Z hz)
  refine ⟨Y,grow,hY,dy,ay,?_⟩
  intro e de
  by_contra miss
  have current : e∈missing Y n := Finset.mem_filter.mpr ⟨Finset.mem_univ _,de,miss⟩
  have inc : missing Y n ⊆ missing X n := by
    intro t ht
    obtain ⟨dt,out⟩ := (Finset.mem_filter.mp ht).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,dt,fun h => out (grow h)⟩
  obtain ⟨C,ec,closed,admissible⟩ := blocks e (inc current)
  let D := C ∩ missing Y n
  have keep : W112.StoppingComponents.Isolated D Y n := by
    refine ⟨Finset.inter_subset_right,?_⟩
    intro f hf q hq near
    exact Finset.mem_inter.mpr ⟨closed.2 f (Finset.mem_inter.mp hf).1 q (inc hq) near,hq⟩
  have shift : n-1+1=n := by omega
  have allstop : Stopping (missing Y n) := by
    have result := W112.StoppingFamilies.missing_stops (d:=n-1) hY dy ay (by omega) maximal
    rwa [shift] at result
  have stop : Stopping D := by
    intro t ht j off
    obtain ⟨q,hq,jq,sub⟩ := allstop t (keep.1 ht) j off
    have cap := Finset.card_le_card (Finset.union_subset (Finset.subset_insert j t) sub)
    rw [Finset.card_insert_of_notMem off,(Finset.mem_filter.mp (keep.1 ht)).2.1] at cap
    exact ⟨q,keep.2 t ht q hq cap,jq,sub⟩
  have ne : D.Nonempty := ⟨e,Finset.mem_inter.mpr ⟨ec,current⟩⟩
  have complete (s : Face m) (ds : s.card=n-1) := grow (lower s ds)
  obtain ⟨cost,T,dt,_,sharp⟩ := stopping_obstruction hn hu ay complete keep.1 stop ne
  have cap : D.card ≤ C.card := Finset.card_le_card Finset.inter_subset_left
  rcases admissible with small | ⟨few,noTriple⟩
  · omega
  · rcases sharp with triple | large
    · exact noTriple D Finset.inter_subset_left ne stop T dt triple
    · omega

end W112.StoppingIncidence
