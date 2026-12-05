import Mathlib.Combinatorics.SetFamily.KruskalKatona
import Mathlib.Order.Interval.Finset.Fin

/-! The exact iterated Kruskal–Katona shadow of 2r uniform r-sets.
Removing the last r-face from two adjacent (r+1)-simplices preserves every
positive shadow, since each shadow face has two separate enlargements. -/
namespace W112.TwoBlockShadow
open Finset _root_.Colex
open scoped FinsetFamily

abbrev Face (m : ℕ) := Finset (Fin m)
abbrev Family (m : ℕ) := Finset (Face m)

private theorem union_card {m r p : ℕ} {P U V : Face m}
    (pCard : P.card=r) (uCard : U.card=r+1) (vCard : V.card=r+1) (meet : U ∩ V=P) :
    (U.powersetCard p ∪ V.powersetCard p).card + r.choose p = 2*((r+1).choose p) := by
  have same : U.powersetCard p ∩ V.powersetCard p = P.powersetCard p := by
    ext s
    simp only [Finset.mem_inter,Finset.mem_powersetCard,←meet,Finset.subset_inter_iff]
    tauto
  have h := Finset.card_union_add_card_inter (U.powersetCard p) (V.powersetCard p)
  rw [same,Finset.card_powersetCard,Finset.card_powersetCard,Finset.card_powersetCard,pCard,uCard,vCard] at h
  omega

/-- Every family of at least 2r uniform r-sets has all positive lower shadows
at least as large as the two-block initial segment. -/
theorem shadow_bound {m r i : ℕ} (S : Family m)
    (uniform : (S : Set (Face m)).Sized r) (multiple : 2*r≤S.card)
    (room : r+2≤ m) (hp : 1≤i) (hi : i≤r) :
    (r+1).choose (i+1) + r.choose (i+1) ≤ ((Finset.shadow^[i]) S).card := by
  classical
  let a : Fin m := ⟨r,by omega⟩
  let b : Fin m := ⟨r+1,by omega⟩
  let P := Finset.Iio a
  let U := insert a P
  let V := insert b P
  let D := U.powersetCard r ∪ V.powersetCard r
  have va : a.val=r := rfl
  have vb : b.val=r+1 := rfl
  have ab : a≠b := fun h => by have e := congrArg Fin.val h;omega
  have pCard : P.card=r := by change (Finset.Iio a).card=r;rw [Fin.card_Iio,va]
  have outA : a∉P := by change a∉Finset.Iio a;simp
  have outB : b∉P := by
    change b∉Finset.Iio a
    rw [Finset.mem_Iio]
    change ¬b.val<a.val
    omega
  have uCard : U.card=r+1 := by dsimp [U];rw [Finset.card_insert_of_notMem outA,pCard]
  have vCard : V.card=r+1 := by dsimp [V];rw [Finset.card_insert_of_notMem outB,pCard]
  have meet : U ∩ V=P := by
    ext x
    change (x∈insert a P ∩ insert b P) ↔ _
    simp only [Finset.mem_inter,Finset.mem_insert]
    aesop
  have char (s : Face m) : s∈D ↔ s.card=r ∧ (∀ x∈s, x.val≤r+1) ∧ ¬(a∈s ∧ b∈s) := by
    constructor
    · intro h
      have single (p : Fin m) (bound : p.val≤r+1) (contain : s⊆insert p P) :
          ∀ x∈s, x.val≤r+1 := by
        intro x hx
        rcases Finset.mem_insert.mp (contain hx) with eq | low
        · simpa only [eq] using bound
        · have lt : x<a := Finset.mem_Iio.mp low
          change x.val<a.val at lt
          omega
      rcases Finset.mem_union.mp h with h|h
      · obtain ⟨c,z⟩ := Finset.mem_powersetCard.mp h
        refine ⟨z,single a (by omega) c,?_⟩
        rintro ⟨_,hb⟩
        exact (Finset.mem_insert.mp (c hb)).elim ab.symm outB
      · obtain ⟨c,z⟩ := Finset.mem_powersetCard.mp h
        refine ⟨z,single b (by omega) c,?_⟩
        rintro ⟨ha,_⟩
        exact (Finset.mem_insert.mp (c ha)).elim ab outA
    · rintro ⟨sz,bound,avoid⟩
      have inside (x : Fin m) (hx : x∈s) : x∈P ∨ x=a ∨ x=b := by
        by_cases lt : x.val<a.val
        · exact Or.inl (Finset.mem_Iio.mpr lt)
        · have l := bound x hx
          by_cases eq : x.val=a.val
          · exact Or.inr (Or.inl (Fin.ext eq))
          · exact Or.inr (Or.inr (Fin.ext (by omega)))
      by_cases hr : a∈s
      · apply Finset.mem_union_left
        refine Finset.mem_powersetCard.mpr ⟨?_,sz⟩
        intro x hx
        rcases inside x hx with px|eq|eq
        · exact Finset.mem_insert_of_mem px
        · exact Finset.mem_insert.mpr (Or.inl eq)
        · exact False.elim (avoid ⟨hr,eq ▸ hx⟩)
      · apply Finset.mem_union_right
        refine Finset.mem_powersetCard.mpr ⟨?_,sz⟩
        intro x hx
        rcases inside x hx with px|eq|eq
        · exact Finset.mem_insert_of_mem px
        · exact False.elim (hr (eq ▸ hx))
        · exact Finset.mem_insert.mpr (Or.inl eq)
  have initial : Finset.Colex.IsInitSeg D r := by
    refine ⟨fun s hs => ((char s).mp hs).1,?_⟩
    intro s t hs hts
    obtain ⟨_,bound,avoid⟩ := (char s).mp hs
    have lower := Finset.Colex.toColex_le_toColex.mp hts.1.le
    apply (char t).mpr
    refine ⟨hts.2,?_,?_⟩
    · intro x hx
      by_contra! above
      have no : x∉s := fun yes => (not_le_of_gt above) (bound x yes)
      obtain ⟨y,hy,_,xy⟩ := lower hx no
      have l := bound y hy
      change x.val≤y.val at xy
      omega
    · rintro ⟨at_,bt⟩
      by_cases bs : b∈s
      · have na : a∉s := fun h => avoid ⟨h,bs⟩
        obtain ⟨y,hy,no,ge⟩ := lower at_ na
        have l := bound y hy
        change a.val≤y.val at ge
        by_cases eq : y.val=a.val
        · exact no ((Fin.ext eq : y=a) ▸ at_)
        · exact no ((Fin.ext (by omega) : y=b) ▸ bt)
      · obtain ⟨y,hy,no,ge⟩ := lower bt bs
        have l := bound y hy
        change b.val≤y.val at ge
        exact no ((Fin.ext (by omega) : y=b) ▸ bt)
  have size : D.card=2*r+1 := by
    have z := union_card (p:=r) pCard uCard vCard meet
    change D.card + _ = _ at z
    rw [Nat.choose_succ_self_right,Nat.choose_self] at z
    omega
  obtain ⟨top,htop,best⟩ := Finset.exists_max_image D toColex (Finset.card_pos.mp (by omega))
  let C := D.erase top
  have cSize : C.card=2*r := by change (D.erase top).card=2*r; rw [Finset.card_erase_of_mem htop,size];omega
  have cInit : Finset.Colex.IsInitSeg C r := by
    refine ⟨fun s hs => initial.1 (Finset.mem_erase.mp hs).2,?_⟩
    intro s t hs low
    obtain ⟨ne,member⟩ := Finset.mem_erase.mp hs
    refine Finset.mem_erase.mpr ⟨?_,initial.2 member low⟩
    intro eq
    subst t
    exact (not_lt_of_ge (best s member)) low.1
  have contains (Q : Face m) (qCard : Q.card=r+1) (block : Q.powersetCard r ⊆ D)
      {t : Face m} (ht : t ∈ Q.powersetCard (r-i)) : t ∈ ((Finset.shadow^[i]) C) := by
    obtain ⟨sub,sz⟩ := Finset.mem_powersetCard.mp ht
    have available : 1<(Q \ t).card := by rw [Finset.card_sdiff_of_subset sub,qCard,sz];omega
    obtain ⟨x,hx,y,hy,ne⟩ := Finset.one_lt_card.mp available
    obtain ⟨u,um,diff⟩ : ∃ u∈Q \ t, Q.erase u≠top := by
      by_cases eq : Q.erase x=top
      · refine ⟨y,hy,?_⟩
        intro eq'
        have hit : x∈Q.erase y := Finset.mem_erase.mpr ⟨ne,(Finset.mem_sdiff.mp hx).1⟩
        rw [eq',←eq] at hit
        exact Finset.notMem_erase x Q hit
      · exact ⟨x,hx,eq⟩
    obtain ⟨uq,ut⟩ := Finset.mem_sdiff.mp um
    have er : (Q.erase u).card=r := by rw [Finset.card_erase_of_mem uq,qCard];omega
    have incl : t⊆Q.erase u := fun z hz => Finset.mem_erase.mpr ⟨fun eq => ut (eq ▸ hz),sub hz⟩
    apply Finset.mem_shadow_iterate_iff_exists_sdiff.mpr
    refine ⟨Q.erase u,Finset.mem_erase.mpr ⟨diff,block (Finset.mem_powersetCard.mpr
      ⟨Finset.erase_subset _ _,er⟩)⟩,incl,?_⟩
    rw [Finset.card_sdiff_of_subset incl,er,sz]
    omega
  have inc : U.powersetCard (r-i) ∪ V.powersetCard (r-i) ⊆ ((Finset.shadow^[i]) C) :=
    Finset.union_subset (fun _ => contains U uCard Finset.subset_union_left)
      (fun _ => contains V vCard Finset.subset_union_right)
  have cap := (Finset.card_le_card inc).trans
    (Finset.iterated_kk (k:=i) uniform (cSize ▸ multiple) cInit)
  have formula := union_card (p:=r-i) pCard uCard vCard meet
  have v₁ : (r+1).choose (r-i)=(r+1).choose (i+1) := by
    have e : r-i=r+1-(i+1) := by omega
    rw [e,Nat.choose_symm (by omega)]
  rw [v₁,Nat.choose_symm hi] at formula
  have arithmetic (L H P Q : ℕ) (eq : L+P=2*H) (pascal : H=P+Q) : H+Q=L := by omega
  exact (arithmetic _ _ _ _ formula (Nat.choose_succ_succ r i)).le.trans cap

end W112.TwoBlockShadow
