import TraceSmall
import ThreeEdgeStar
import MissingCoboundary

/-! Constant exterior labels in the tight H2 count are incompatible with
the physical binary pairing on the original mesh. -/
namespace W112.TraceConstant
open OMA.R_mo_364725_R2 W112.SecondWeight W112.StoppingFamilies W112.TraceSaturation W112.TraceSmall

def eligible {m : ℕ} (M : Family m) (p : ℕ) (T : Face m) : Family m :=
  (T.powersetCard (p-1)).filter (fun r => (T.powersetCard p).filter (r ⊆ ·) ⊆ M.filter (· ⊆ T))

private theorem erase_form {m p : ℕ} {T f : Face m} (dt : T.card=p+1) (df : f.card=p) (sub : f⊆T) :
    ∃x∈T,x∉f ∧ f=T.erase x := by
  classical
  have pos : 0<(T \ f).card := by rw [Finset.card_sdiff_of_subset sub,dt,df];omega
  obtain ⟨x,hx⟩ := Finset.card_pos.mp pos
  obtain ⟨xt,xf⟩ := Finset.mem_sdiff.mp hx
  exact ⟨x,xt,xf,Finset.eq_of_subset_of_card_le
    (fun y hy => Finset.mem_erase.mpr ⟨fun eq => xf (eq ▸ hy),sub hy⟩)
    (by rw [Finset.card_erase_of_mem xt,dt,df];omega)⟩

private theorem subtract_twice {m : ℕ} {U s : Face m} (ss : s⊆U) : U \ (U \ s)=s := by
  ext x
  simp only [Finset.mem_sdiff]
  constructor
  · tauto
  · intro h
    exact ⟨ss h,fun z => z.2 h⟩

/-- In the constant three-element label, all omission pairs join one common
unmarked vertex to the three marked vertices of T. -/
theorem constant_shape {m p : ℕ} {M : Family m} {T : Face m} {w : Fin m}
    (hp : 2≤p) (dt : T.card=p+1) (degrees : ∀s∈M,s.card=p) (stop : Stopping M)
    (outer : w∉T) (three : (M.filter (· ⊆ T)).card=3)
    (triple : (traces M p T w).card=3) (apart : Disjoint (traces M p T w) (eligible M p T)) :
    ∃ x : Fin m,x∉marked M T ∧
      (traces M p T w).image (fun r => T \ r)=(marked M T).image (fun a => ({a,x} : Face m)) := by
  classical
  let A := marked M T
  let L := traces M p T w
  let E := L.image (fun r => T \ r)
  have layer (r : Face m) (hr : r∈L) : r⊆T ∧ r.card=p-1 :=
    Finset.mem_powersetCard.mp (Finset.mem_filter.mp hr).1
  have weak (e : Face m) (he : e∈M) (u : Fin m) (ue : u∉e) :
      ∃f∈M,f≠e ∧ f⊆insert u e := by
    obtain ⟨f,hf,uf,sub⟩ := stop e he u ue
    exact ⟨f,hf,fun eq => ue (eq ▸ uf),sub⟩
  have inject : Set.InjOn (fun r : Face m => T \ r) (↑L : Set (Face m)) := by
    intro r hr s hs eq
    have e := congrArg (fun t : Face m => T \ t) eq
    simpa only [subtract_twice (layer r hr).1,subtract_twice (layer s hs).1] using e
  have e3 : E.card=3 := by change (L.image _).card=_; rw [Finset.card_image_of_injOn inject];exact triple
  have a3 : A.card=3 := (marked_count degrees dt).symm.trans three
  apply W112.ThreeEdgeStar.classify (E:=E) a3 e3
  · intro e he
    obtain ⟨r,hr,eq⟩ := Finset.mem_image.mp he
    rw [←eq,Finset.card_sdiff_of_subset (layer r hr).1,dt,(layer r hr).2]
    omega
  · intro e he covered
    obtain ⟨r,hr,eq⟩ := Finset.mem_image.mp he
    apply Finset.disjoint_left.mp apart hr
    refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hr).1,?_⟩
    intro f hf
    obtain ⟨fm,rf⟩ := Finset.mem_filter.mp hf
    obtain ⟨ft,df⟩ := Finset.mem_powersetCard.mp fm
    obtain ⟨x,xt,xf,shape⟩ := erase_form dt df ft
    have xe : x∈e := eq ▸ Finset.mem_sdiff.mpr ⟨xt,fun h => xf (rf h)⟩
    have markedX := (Finset.mem_filter.mp (covered xe)).2
    exact Finset.mem_filter.mpr ⟨shape ▸ markedX,ft⟩
  · intro a ha
    obtain ⟨at_,hit⟩ := Finset.mem_filter.mp ha
    obtain ⟨r,hr,sub⟩ := child_subface hp degrees weak outer hit (Finset.erase_subset a T)
    refine ⟨T \ r,Finset.mem_image.mpr ⟨r,hr,rfl⟩,Finset.mem_sdiff.mpr ⟨at_,?_⟩⟩
    intro ar
    exact Finset.notMem_erase a T (sub ar)
  · intro e he x xe outside
    obtain ⟨r,hr,eq⟩ := Finset.mem_image.mp he
    have te : x∈T \ r := eq ▸ xe
    obtain ⟨xt,xr⟩ := Finset.mem_sdiff.mp te
    have miss : T.erase x∉M := fun yes => outside (Finset.mem_filter.mpr ⟨xt,yes⟩)
    have parent : T.erase x∈(T.powersetCard p).filter (r ⊆ ·) := Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.erase_subset _ _,by rw [Finset.card_erase_of_mem xt,dt];omega⟩,
        fun y hy => Finset.mem_erase.mpr ⟨fun zy => xr (zy ▸ hy),(layer r hr).1 hy⟩⟩
    obtain ⟨q,hq,qr,inside⟩ := second_child hp degrees weak outer hr parent miss
    refine ⟨T \ q,Finset.mem_image.mpr ⟨q,hq,rfl⟩,?_,Finset.mem_sdiff.mpr ⟨xt,?_⟩⟩
    · intro same
      exact qr (inject hq hr (same.trans eq.symm))
    · intro xq
      exact Finset.notMem_erase x T (inside xq)


/-- The common-star shape has a nonzero binary cut supported on its actual
missing p-ridges. The sole potential exception in either full star is the
same p-face T.erase x and cancels from their symmetric difference. -/
theorem exclude_constant {m p : ℕ} {Y M : Family m} {T : Face m} {w : Fin m}
    (hp : 2≤p) (dt : T.card=p+1) (degrees : ∀s∈M,s.card=p) (stop : Stopping M)
    (outer : w∉T) (three : (M.filter (· ⊆ T)).card=3)
    (triple : (traces M p T w).card=3) (apart : Disjoint (traces M p T w) (eligible M p T))
    (constant : ∀v∈Tᶜ,traces M p T v=traces M p T w)
    (ha : OMA.S_mo_364725.Acyclic Y) (lower : ∀ f : Face m,f.card=p-1 → f∈Y)
    (absent : M⊆missing Y p) : False := by
  classical
  obtain ⟨x,xOut,shape⟩ := constant_shape hp dt degrees stop outer three triple apart
  let A := marked M T
  let L := traces M p T w
  have a3 : A.card=3 := (marked_count degrees dt).symm.trans three
  obtain ⟨a,am,b,bm,ab⟩ := Finset.one_lt_card.mp (show 1<A.card by omega)
  have get (y : Fin m) (ym : y∈A) : ∃r∈L,T \ r={y,x} := by
    apply Finset.mem_image.mp
    rw [shape]
    exact Finset.mem_image.mpr ⟨y,ym,rfl⟩
  obtain ⟨r,hr,er⟩ := get a am
  obtain ⟨q,hq,eq⟩ := get b bm
  have layer (f : Face m) (hf : f∈L) : f⊆T ∧ f.card=p-1 :=
    Finset.mem_powersetCard.mp (Finset.mem_filter.mp hf).1
  have rq : r≠q := by
    intro same
    have pairs : ({a,x} : Face m)={b,x} := er.symm.trans (same ▸ eq)
    have ax : a≠x := fun e => xOut (e ▸ am)
    have ain : a∈({b,x} : Face m) := pairs ▸ Finset.mem_insert_self _ _
    exact (Finset.mem_insert.mp ain).elim ab (fun h => ax (Finset.mem_singleton.mp h))
  have uniqueOld (y : Fin m) (ym : y∈A) (f : Face m) (hf : f∈L) (edge : T \ f={y,x}) :
      T.erase x∈star (p-1) f ∧ ∀s∈star (p-1) f,s∉M → s=T.erase x := by
    obtain ⟨ft,df⟩ := layer f hf
    have xin : x∈T \ f := by rw [edge];simp
    obtain ⟨xt,xf⟩ := Finset.mem_sdiff.mp xin
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,?_⟩,?_⟩
    · rw [Finset.card_erase_of_mem xt,dt];omega
    · exact fun z hz => Finset.mem_erase.mpr ⟨fun e => xf (e ▸ hz),ft hz⟩
    · intro s hs no
      obtain ⟨ds,fs⟩ := (Finset.mem_filter.mp hs).2
      have ps : s.card=p := by omega
      by_cases st : s⊆T
      · obtain ⟨v,vt,vs,form⟩ := erase_form dt ps st
        have ve : v∈T \ f := Finset.mem_sdiff.mpr ⟨vt,fun h => vs (fs h)⟩
        rw [edge] at ve
        rcases Finset.mem_insert.mp ve with vy|vx
        · subst v
          exact False.elim (no (form ▸ (Finset.mem_filter.mp ym).2))
        · exact Finset.mem_singleton.mp vx ▸ form
      · obtain ⟨v,vs,vt⟩ := Finset.not_subset.mp st
        have vf : v∉f := fun h => vt (ft h)
        have form : insert v f=s := Finset.eq_of_subset_of_card_le (Finset.insert_subset vs fs)
          (by rw [Finset.card_insert_of_notMem vf,df,ps];omega)
        have other : f∈traces M p T v := by rw [constant v (Finset.mem_compl.mpr vt)];exact hf
        exact False.elim (no (form ▸ (Finset.mem_filter.mp other).2))
  obtain ⟨rEx,rOld⟩ := uniqueOld a am r hr er
  obtain ⟨qEx,qOld⟩ := uniqueOld b bm q hq eq
  have wr : w∉r := fun h => outer ((layer r hr).1 h)
  have member : insert w r∈star (p-1) r := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,by rw [Finset.card_insert_of_notMem wr,(layer r hr).2],Finset.subset_insert _ _⟩
  have notOther : insert w r∉star (p-1) q := by
    intro h
    have qs := (Finset.mem_filter.mp h).2.2
    have qr : q⊆r := fun z hz => (Finset.mem_insert.mp (qs hz)).resolve_left
      (fun e => outer (e ▸ (layer q hq).1 hz))
    exact rq (Finset.eq_of_subset_of_card_le qr (by rw [(layer r hr).2,(layer q hq).2])).symm
  apply W112.MissingCoboundary.no_xor_stars hp ha lower (layer r hr).2 (layer q hq).2
    ⟨insert w r,Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨member,notOther⟩)⟩
  intro s hs
  apply absent
  by_contra no
  rcases Finset.mem_union.mp hs with left|right
  · obtain ⟨sr,nq⟩ := Finset.mem_sdiff.mp left
    exact nq (rOld s sr no ▸ qEx)
  · obtain ⟨sq,nr⟩ := Finset.mem_sdiff.mp right
    exact nr (qOld s sq no ▸ rEx)

end W112.TraceConstant
