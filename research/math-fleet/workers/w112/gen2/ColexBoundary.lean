import Mathlib.Combinatorics.SetFamily.KruskalKatona

/-! Exact iterated Kruskal–Katona bounds at any initial segment of the two-missing-vertex layer. -/
namespace W112.ColexBoundary
open Finset _root_.Colex
open scoped FinsetFamily
abbrev Face (m : ℕ) := Finset (Fin m)
abbrev Family (m : ℕ) := Finset (Face m)

private def segment {m : ℕ} (U P : Face m) (s : ℕ) : Family m :=
  (U.powersetCard s).filter (fun t => ¬U \ P ⊆ t)

private theorem subtract_twice {m : ℕ} {U t : Face m} (sub : t⊆U) : U \ (U \ t)=t := by
  ext v
  simp only [Finset.mem_sdiff]
  constructor
  · tauto
  · intro inside
    exact ⟨sub inside,fun h => h.2 inside⟩

private theorem count_segment {m j : ℕ} {U P : Face m} (pu : P⊆U) (fit : j≤U.card) :
    (segment U P (U.card-j)).card + P.card.choose j=U.card.choose j := by
  classical
  let Q := (U.powersetCard j) \ (P.powersetCard j)
  have bij : (segment U P (U.card-j)).card=Q.card := by
    apply Finset.card_bij (fun t _ => U \ t)
    · intro t ht
      obtain ⟨mem,avoid⟩ := Finset.mem_filter.mp ht
      obtain ⟨tu,sz⟩ := Finset.mem_powersetCard.mp mem
      have d : (U \ t).card=j := by rw [Finset.card_sdiff_of_subset tu,sz];omega
      apply Finset.mem_sdiff.mpr
      refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset,d⟩,?_⟩
      intro allP
      obtain ⟨x,xup,xt⟩ := Finset.not_subset.mp avoid
      obtain ⟨xu,xp⟩ := Finset.mem_sdiff.mp xup
      exact xp ((Finset.mem_powersetCard.mp allP).1 (Finset.mem_sdiff.mpr ⟨xu,xt⟩))
    · intro s hs t ht eq
      have su := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hs).1).1
      have tu := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp ht).1).1
      have eq' := congrArg (fun a : Face m => U \ a) eq
      simpa only [subtract_twice su,subtract_twice tu] using eq'
    · intro q hq
      obtain ⟨mem,no⟩ := Finset.mem_sdiff.mp hq
      obtain ⟨qu,dq⟩ := Finset.mem_powersetCard.mp mem
      refine ⟨U \ q,Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.sdiff_subset,by rw [Finset.card_sdiff_of_subset qu,dq]⟩,?_⟩,subtract_twice qu⟩
      intro cover
      apply no
      refine Finset.mem_powersetCard.mpr ⟨?_,dq⟩
      intro x xq
      by_contra xp
      exact (Finset.mem_sdiff.mp (cover (Finset.mem_sdiff.mpr ⟨qu xq,xp⟩))).2 xq
  have nested : P.powersetCard j ⊆ U.powersetCard j := by
    intro t ht
    obtain ⟨sub,dt⟩ := Finset.mem_powersetCard.mp ht
    exact Finset.mem_powersetCard.mpr ⟨sub.trans pu,dt⟩
  rw [bij,show Q.card=(U.powersetCard j).card-(P.powersetCard j).card from
    Finset.card_sdiff_of_subset nested,Finset.card_powersetCard,Finset.card_powersetCard]
  have le := Finset.card_le_card nested
  simp only [Finset.card_powersetCard] at le
  omega


/-- On the first r+2 vertices, the first binom(r+2,2)−binom(b,2)
uniform r-sets omit at least one vertex from the final r+2−b vertices.
All iterated shadows have the same description, including degrees 0 and r. -/
theorem shadow_bound {m r b i : ℕ} (S : Family m) (uniform : (S : Set (Face m)).Sized r)
    (many : (r+2).choose 2-b.choose 2 ≤ S.card) (room : r+2 ≤ m) (cut : b ≤ r+1) (hi : i≤r) :
    (r+2).choose (i+2)-b.choose (i+2) ≤ ((Finset.shadow^[i]) S).card := by
  classical
  let a : Fin m := ⟨b,by omega⟩
  let b' : Fin m := ⟨r+1,by omega⟩
  let P := Finset.Iio a
  let U := insert b' (Finset.Iio b')
  have va : a.val=b := rfl
  have vb : b'.val=r+1 := rfl
  have pSize : P.card=b := by change (Finset.Iio a).card=_;rw [Fin.card_Iio,va]
  have uSize : U.card=r+2 := by
    change (insert b' (Finset.Iio b')).card=_
    rw [Finset.card_insert_of_notMem (by simp),Fin.card_Iio,vb]
  have inU (x : Fin m) : x∈U ↔ x.val≤b'.val := by
    change x∈insert b' (Finset.Iio b') ↔ _
    rw [Finset.mem_insert,Finset.mem_Iio]
    constructor
    · rintro (eq|lt)
      · exact eq ▸ le_rfl
      · exact le_of_lt lt
    · intro le
      rcases lt_or_eq_of_le le with lt|eq
      · exact Or.inr lt
      · exact Or.inl (Fin.ext eq)
  have pu : P⊆U := by
    intro x hx
    have lt : x<a := Finset.mem_Iio.mp hx
    change x.val<a.val at lt
    exact (inU x).mpr (by omega)
  have count (j : ℕ) (fit : j≤r+2) :
      (segment U P (r+2-j)).card = (r+2).choose j-b.choose j := by
    have eq := count_segment (j:=j) pu (by omega)
    rw [uSize,pSize] at eq
    omega
  let D := segment U P r
  have dSize : D.card=(r+2).choose 2-b.choose 2 := by
    have v := count 2 (by omega)
    rwa [show r+2-2=r by omega] at v
  have initial : Finset.Colex.IsInitSeg D r := by
    refine ⟨fun s hs => (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hs).1).2,?_⟩
    intro s t hs low
    obtain ⟨mem,avoid⟩ := Finset.mem_filter.mp hs
    have su := (Finset.mem_powersetCard.mp mem).1
    have order := Finset.Colex.toColex_le_toColex.mp low.1.le
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powersetCard.mpr ⟨?_,low.2⟩,?_⟩
    · intro x hx
      apply (inU x).mpr
      by_contra! large
      have ns : x∉s := fun h => (not_le_of_gt large) ((inU x).mp (su h))
      obtain ⟨y,hy,_,xy⟩ := order hx ns
      have bound := (inU y).mp (su hy)
      exact (not_le_of_gt large) ((show x.val≤y.val from xy).trans bound)
    · intro allTop
      obtain ⟨x,top,ns⟩ := Finset.not_subset.mp avoid
      obtain ⟨y,hy,no,xy⟩ := order (allTop top) ns
      apply no
      apply allTop
      refine Finset.mem_sdiff.mpr ⟨su hy,?_⟩
      intro yp
      have ya : y<a := Finset.mem_Iio.mp yp
      change y.val<a.val at ya
      exact (Finset.mem_sdiff.mp top).2 (Finset.mem_Iio.mpr (show x<a from (show x.val≤y.val from xy).trans_lt ya))
  have shadows : segment U P (r-i) ⊆ ((Finset.shadow^[i]) D) := by
    intro t ht
    obtain ⟨tm,avoid⟩ := Finset.mem_filter.mp ht
    obtain ⟨tu,dt⟩ := Finset.mem_powersetCard.mp tm
    obtain ⟨y,top,yt⟩ := Finset.not_subset.mp avoid
    have yu := (Finset.mem_sdiff.mp top).1
    let Q := U.erase y
    have dq : Q.card=r+1 := by change (U.erase y).card=_;rw [Finset.card_erase_of_mem yu,uSize];omega
    have tq : t⊆Q := fun x hx => Finset.mem_erase.mpr ⟨fun eq => yt (eq ▸ hx),tu hx⟩
    have out : 0<(Q \ t).card := by rw [Finset.card_sdiff_of_subset tq,dq,dt];omega
    obtain ⟨z,hz⟩ := Finset.card_pos.mp out
    obtain ⟨zq,zt⟩ := Finset.mem_sdiff.mp hz
    have dr : (Q.erase z).card=r := by rw [Finset.card_erase_of_mem zq,dq];omega
    have incl : t⊆Q.erase z := fun x hx => Finset.mem_erase.mpr ⟨fun eq => zt (eq ▸ hx),tq hx⟩
    have member : Q.erase z∈D := Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨(Finset.erase_subset _ _).trans (Finset.erase_subset _ _),dr⟩,
        fun full => Finset.notMem_erase y U (Finset.mem_of_mem_erase (full top))⟩
    exact Finset.mem_shadow_iterate_iff_exists_sdiff.mpr ⟨Q.erase z,member,incl,by
      rw [Finset.card_sdiff_of_subset incl,dr,dt];omega⟩
  have bound := (Finset.card_le_card shadows).trans
    (Finset.iterated_kk (k:=i) uniform (dSize ▸ many) initial)
  have eq := count (i+2) (by omega)
  rw [show r+2-(i+2)=r-i by omega] at eq
  rwa [eq] at bound

end W112.ColexBoundary
