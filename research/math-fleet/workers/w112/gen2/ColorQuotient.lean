import ColorFibers

/-! Binary coface independence descends through a proper coloring on the actual board. -/
namespace W112.ColorQuotient
open OMA.S_mo_364725 OMA.R_mo_364725_R2 W112.SecondWeight W112.StoppingFamilies W112.ColorFibers

def liftFamily {m k : ℕ} (C : Family m) (color : Fin m → Fin k) (W : Family k) : Family m :=
  C.filter fun s => s.image color∈W

private theorem collision_pair {m k p : ℕ} {C : Family m} (color : Fin m → Fin k)
    (degrees : ∀ s∈C,s.card=p) (proper : ∀ s∈C,Set.InjOn color (↑s : Set (Fin m)))
    (stop : Stopping C) (W : Family k) {T : Face m} (dt : T.card=p+1)
    (collision : ¬Set.InjOn color (↑T : Set (Fin m)))
    (occ : ((liftFamily C color W).filter (· ⊆ T)).Nonempty) :
    ((liftFamily C color W).filter (· ⊆ T)).card=2 := by
  classical
  obtain ⟨s,hs⟩ := occ
  obtain ⟨marked,sT⟩ := Finset.mem_filter.mp hs
  obtain ⟨sc,paint⟩ := (Finset.mem_filter.mp marked)
  have ds := degrees s sc
  have cap : (T.image color).card≤p := by
    by_contra big
    have le : (T.image color).card≤T.card := Finset.card_image_le
    exact collision (Finset.injOn_of_card_image_eq (by omega))
  have sameColor (r : Face m) (rc : r∈C) (rT : r⊆T) : r.image color=T.image color :=
    Finset.eq_of_subset_of_card_le (Finset.image_subset_image rT)
      (by rw [Finset.card_image_of_injOn (proper r rc),degrees r rc]; exact cap)
  have external : ¬T⊆s := by intro h; have := Finset.card_le_card h; omega
  obtain ⟨z,zT,zs⟩ := Finset.not_subset.mp external
  have extend : insert z s=T := Finset.eq_of_subset_of_card_le (Finset.insert_subset zT sT)
    (by rw [Finset.card_insert_of_notMem zs,ds,dt])
  have zx : color z∈s.image color := by
    rw [sameColor s sc sT]
    exact Finset.mem_image.mpr ⟨z,zT,rfl⟩
  obtain ⟨x,xs,equal⟩ := Finset.mem_image.mp zx
  have xz : x≠z := fun e => zs (e ▸ xs)
  have fx (r : Face m) (rc : r∈C) (rt : r⊆T) : r=s ∨ r=T.erase x := by
    have dr := degrees r rc
    by_cases zr : z∈r
    · right
      have xr : x∉r := fun h => xz ((proper r rc) h zr equal)
      apply Finset.eq_of_subset_of_card_le (fun a ha => Finset.mem_erase.mpr ⟨fun e : a=x => xr (e ▸ ha),rt ha⟩)
      rw [Finset.card_erase_of_mem (sT xs),dt,dr]
      omega
    · left
      apply Finset.eq_of_subset_of_card_le (fun a ha => ?_) (by rw [ds,dr])
      have aT := rt ha
      rw [←extend] at aT
      exact (Finset.mem_insert.mp aT).resolve_left (fun e => zr (e ▸ ha))
  obtain ⟨q,qc,zq,qt⟩ := stop s sc z zs
  rw [extend] at qt
  have diff : q≠s := fun e => zs (e ▸ zq)
  have qx := (fx q qc qt).resolve_left diff
  have qm : q∈liftFamily C color W := Finset.mem_filter.mpr ⟨qc,by
    rw [sameColor q qc qt,←sameColor s sc sT]
    exact paint⟩
  have row : (liftFamily C color W).filter (· ⊆ T)={s,q} := by
    ext r
    simp only [Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨rm,rt⟩
      rcases fx r (Finset.mem_filter.mp rm).1 rt with eq | eq
      · exact Or.inl eq
      · exact Or.inr (eq.trans qx.symm)
    · rintro (rfl | rfl)
      · exact ⟨marked,sT⟩
      · exact ⟨qm,qt⟩
  rw [row]
  simp [Ne.symm diff]

private theorem rainbow_row {m k p : ℕ} {C : Family m} (color : Fin m → Fin k)
    (degrees : ∀ s∈C,s.card=p) (proper : ∀ s∈C,Set.InjOn color (↑s : Set (Fin m)))
    (stop : Stopping C) {W : Family k} (known : W⊆C.image (fun s => s.image color))
    {T : Face m} (inj : Set.InjOn color (↑T : Set (Fin m))) :
    ((liftFamily C color W).filter (· ⊆ T)).card = (W.filter (· ⊆ T.image color)).card := by
  classical
  let A := (liftFamily C color W).filter (· ⊆ T)
  have unique : Set.InjOn (fun s : Face m => s.image color) (↑A : Set (Face m)) := by
    intro s hs r hr eq
    change s.image color=r.image color at eq
    have st := (Finset.mem_filter.mp hs).2
    have rt := (Finset.mem_filter.mp hr).2
    ext x
    constructor
    · intro hx
      have hit : color x∈r.image color := by rw [←eq]; exact Finset.mem_image.mpr ⟨x,hx,rfl⟩
      obtain ⟨y,yr,same⟩ := Finset.mem_image.mp hit
      exact (inj (rt yr) (st hx) same) ▸ yr
    · intro hx
      have hit : color x∈s.image color := by rw [eq]; exact Finset.mem_image.mpr ⟨x,hx,rfl⟩
      obtain ⟨y,ys,same⟩ := Finset.mem_image.mp hit
      exact (inj (st ys) (rt hx) same) ▸ ys
  have image : A.image (fun s => s.image color)=W.filter (· ⊆ T.image color) := by
    ext q
    constructor
    · intro hq
      obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨sm,st⟩ := Finset.mem_filter.mp hs
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp sm).2,Finset.image_subset_image st⟩
    · intro hq
      obtain ⟨qw,qt⟩ := Finset.mem_filter.mp hq
      obtain ⟨r,rc,rq⟩ := Finset.mem_image.mp (known qw)
      let s := T.filter (fun v => color v∈q)
      have st : s⊆T := Finset.filter_subset _ _
      have si : Set.InjOn color (↑s : Set (Fin m)) := fun _ hx _ hy eq => inj (st hx) (st hy) eq
      have sq : s.image color=q := by
        ext z
        constructor
        · intro hz
          obtain ⟨v,vs,rfl⟩ := Finset.mem_image.mp hz
          exact (Finset.mem_filter.mp vs).2
        · intro zq
          obtain ⟨v,vt,vz⟩ := Finset.mem_image.mp (qt zq)
          exact Finset.mem_image.mpr ⟨v,Finset.mem_filter.mpr ⟨vt,vz ▸ zq⟩,vz⟩
      have ds : s.card=p := by
        rw [←Finset.card_image_of_injOn si,sq,←rq,Finset.card_image_of_injOn (proper r rc),degrees r rc]
      have sc := full_fiber color degrees proper stop ds si ⟨r,rc,sq.trans rq.symm⟩
      exact Finset.mem_image.mpr ⟨s,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨sc,sq ▸ qw⟩,st⟩,sq⟩
  change A.card=_
  rw [←Finset.card_image_of_injOn unique,image]

/-- Every nonempty family of supported color faces has an odd coface
contained in the actually used colors. -/
theorem odd_color_subfamily {m k p : ℕ} {C : Family m} (color : Fin m → Fin k)
    (degrees : ∀ s∈C,s.card=p) (proper : ∀ s∈C,Set.InjOn color (↑s : Set (Fin m)))
    (stop : Stopping C)
    (independent : ∀ D : Family m,D⊆C → D.Nonempty →
      ∃ T : Face m,T.card=p+1 ∧ Odd ((D.filter (· ⊆ T)).card))
    {W : Family k} (known : W⊆C.image (fun s => s.image color)) (nonempty : W.Nonempty) :
    ∃ U : Face k,U.card=p+1 ∧ U⊆Finset.univ.image color ∧ Odd ((W.filter (· ⊆ U)).card) := by
  classical
  obtain ⟨q,qw⟩ := nonempty
  obtain ⟨s,sc,sq⟩ := Finset.mem_image.mp (known qw)
  have hit : (liftFamily C color W).Nonempty := ⟨s,Finset.mem_filter.mpr ⟨sc,sq ▸ qw⟩⟩
  obtain ⟨T,dt,odd⟩ := independent (liftFamily C color W) (Finset.filter_subset _ _) hit
  by_cases inj : Set.InjOn color (↑T : Set (Fin m))
  · refine ⟨T.image color,by rw [Finset.card_image_of_injOn inj,dt],
      Finset.image_subset_image (Finset.subset_univ T),?_⟩
    rwa [←rainbow_row color degrees proper stop known inj]
  · obtain ⟨j,eq⟩ := odd
    have yes := Finset.card_pos.mp (show 0<((liftFamily C color W).filter (· ⊆ T)).card by rw [eq]; omega)
    have two := collision_pair color degrees proper stop W dt inj yes
    rw [two] at eq
    omega

end W112.ColorQuotient
