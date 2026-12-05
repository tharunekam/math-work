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

end W112.TraceConstant
