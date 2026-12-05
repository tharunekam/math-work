import CyclicGapCropCore
import BoseEmptyWindow

/-! An empty cyclic interval is contained in a single gap between adjacent labels. -/

namespace W91.EmptyArcSpacing

open W91.SingerCyclicLags

variable {k M : ℕ} [NeZero k] [NeZero M]

/-- Choose the nearest marked point before the first empty site. Its successor
cannot lie strictly between that point and the start of the empty interval. -/
theorem gap_of_empty {p : ZMod k → ZMod M} (hp : ordered p) (hk : 1 < k)
    {L : ℕ} (t : ZMod M) (ha : ∀ u : ℕ, u < L → t+(u:ZMod M) ∉ Set.range p) :
    ∃ i, L < distance p i 1 := by
  classical
  let b (j : ZMod k) := (t-p j).val
  obtain ⟨i,_,hmin⟩ := Finset.exists_min_image Finset.univ b Finset.univ_nonempty
  refine ⟨i,?_⟩
  have hg := (distance_bounds hp i (j := 1) (by decide) hk).1
  have hgap : distance p i 1 = (p (i+1)-p i).val := by
    simp only [distance,Nat.cast_one]
  by_cases hL : 0 < L
  · have hne : t ≠ p i := by
      intro he
      exact ha 0 hL ⟨i, by simpa only [Nat.cast_zero,add_zero] using he.symm⟩
    have hpos : 0 < b i := ZMod.val_pos.mpr (sub_ne_zero.mpr hne)
    have hbefore : b i < distance p i 1 := by
      by_contra! h
      have hdiff : t-p (i+1)=(t-p i)-(p (i+1)-p i) := by abel
      have hraw : (p (i+1)-p i).val ≤ (t-p i).val := by
        simpa only [hgap,b] using h
      have hback : b (i+1)=b i-distance p i 1 := calc
        _ = ((t-p i)-(p (i+1)-p i)).val := congrArg ZMod.val hdiff
        _ = _ := by rw [hgap,ZMod.val_sub hraw]
      have hm := hmin (i+1) (Finset.mem_univ _)
      omega
    have hgcast : (distance p i 1 : ZMod M)=p (i+1)-p i := by
      rw [hgap,ZMod.natCast_zmod_val]
    have hbcast : ((b i : ℕ) : ZMod M)=t-p i := ZMod.natCast_zmod_val _
    have hit : t+((distance p i 1-b i : ℕ) : ZMod M)=p (i+1) := by
      rw [Nat.cast_sub hbefore.le,hgcast,hbcast]
      abel
    have hend : L ≤ distance p i 1-b i := by
      by_contra! h
      exact ha _ h ⟨i+1,hit.symm⟩
    omega
  · omega

theorem empty_iff_gap {p : ZMod k → ZMod M} (hp : ordered p) (hk : 1 < k) (L : ℕ) :
    (∃ t : ZMod M, ∀ u : ℕ, u < L → t+(u:ZMod M) ∉ Set.range p) ↔
      ∃ i, L < distance p i 1 := by
  constructor
  · rintro ⟨t,ht⟩
    exact gap_of_empty hp hk t ht
  · rintro ⟨i,hi⟩
    refine ⟨p i+1,?_⟩
    intro u hu
    have h := W91.CyclicGapInterval.no_mark_inside hp i (u+1) (by omega) (by omega)
    have he : p i+1+(u:ZMod M)=p i+((u+1:ℕ):ZMod M) := by
      rw [Nat.cast_add,Nat.cast_one,add_assoc,add_comm (1:ZMod M)]
    rwa [he]

/-- W38's empty-window construction gives an actual adjacent gap of at least
2q−1 in its q-mark quadratic Bose ruler for each chosen cyclic isomorphism. -/
theorem quadratic_gap {F E : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype F] [Fintype E] (hsize : Fintype.card E=(Fintype.card F)^2)
    (hq : 2<Fintype.card F) (hM : M=(Fintype.card F)^2-1)
    (e : ZMod M ≃+ Additive Eˣ) (θ : E) (hθ : θ ∉ Set.range (algebraMap F E)) :
    let q := Fintype.card F
    ∃ S : Finset (ZMod M), IsSidon (S : Set (ZMod M)) ∧ S.card=q ∧
      ∃ p : ZMod q → ZMod M, ordered p ∧ Set.range p=(S : Set (ZMod M)) ∧
        ∃ i, 2*(q-1)<distance p i 1 := by
  let : NeZero (Fintype.card F) := ⟨by omega⟩
  obtain ⟨S,hS,hc,t,ht⟩ := W38.BoseEmptyWindow.quadratic_empty_arc hsize hq hM e θ hθ
  obtain ⟨p,hp,hr⟩ := exists_ordered_labels S hc
  exact ⟨S,hS,hc,p,hp,hr,gap_of_empty hp (by omega) t (fun u hu => by rw [hr]; exact ht u hu)⟩

end W91.EmptyArcSpacing
