import RootCounts
import RootExcess

namespace Cage70.Geometry
open Erdos64Cage35 Cage70.RootExcess

abbrev Label35 := Fin 35
abbrev Rel35 := Label35 → Label35 → Bool

theorem linked_relabel {n : ℕ} (R : Fin n → Fin n → Bool) (p l : Equiv.Perm (Fin n)) (x y : Fin n) :
    linked (fun a b => R (p a) (l b)) x y ↔ linked R (p x) (p y) := by
  constructor
  · rintro ⟨ne,z,hx,hy⟩
    exact ⟨fun h => ne (p.injective h), l z, hx, hy⟩
  · rintro ⟨ne,z,hx,hy⟩
    refine ⟨fun h => ne (congrArg p h), l.symm z, ?_, ?_⟩
    · simpa using hx
    · simpa using hy

theorem distant_relabel {n : ℕ} (R : Fin n → Fin n → Bool) (p l : Equiv.Perm (Fin n)) (x y : Fin n) :
    distant (fun a b => R (p a) (l b)) x y ↔ distant R (p x) (p y) := by
  constructor
  · rintro ⟨hne,hn,hnw⟩
    refine ⟨fun h => hne (p.injective h), fun h => hn ((linked_relabel _ _ _ _ _).mpr h), ?_⟩
    intro w hw
    apply hnw (p.symm w)
    exact ⟨(linked_relabel _ _ _ _ _).mpr (by simpa using hw.1),
      (linked_relabel _ _ _ _ _).mpr (by simpa using hw.2)⟩
  · rintro ⟨hne,hn,hnw⟩
    exact ⟨fun h => hne (congrArg p h), fun h => hn ((linked_relabel _ _ _ _ _).mp h),
      fun w hw => hnw (p w) ⟨(linked_relabel _ _ _ _ _).mp hw.1, (linked_relabel _ _ _ _ _).mp hw.2⟩⟩

def Centered (R : Rel35) : Prop := ∀ x l, R x l = true →
  ∃ p q : Equiv.Perm Label35, p 20 = x ∧ q 26 = l ∧ HasTree 35 (fun i j => R (p i) (q j))

/-- A collinear pair among the four points distant from x yields a tree rooting
whose four-by-four residual block has two entries in one column. -/
theorem branch_after_reroot {R : Rel35} (h : ValidInc 35 R) (centers : Centered R)
    {x z u v : Label35} (hne : u ≠ v) (hu : distant R x u) (hv : distant R x v)
    (huz : R u z = true) (hvz : R v z = true) :
    ∃ p q : Equiv.Perm Label35,
      let S := fun a b => R (p a) (q b)
      HasTree 35 S ∧ ∃ i j k : Fin 4, i ≠ j ∧ tailBlock S i k = true ∧ tailBlock S j k = true := by
  obtain ⟨l, hx, hl⟩ := root_with_distant_line h hu huz
  obtain ⟨p,q,hp,hq,ht⟩ := centers x l hx
  let S := fun a b => R (p a) (q b)
  have hs : ValidInc 35 S := h.perm p q
  have uus : distant S 20 (p.symm u) := (distant_relabel R p q _ _).mpr (by simpa [hp] using hu)
  have vvs : distant S 20 (p.symm v) := (distant_relabel R p q _ _).mpr (by simpa [hp] using hv)
  have zzs : distant (fun a b => S b a) 26 (q.symm z) :=
    (distant_relabel (fun a b => R b a) q p _ _).mpr (by simpa [hq] using hl)
  have idx (a : Label35) (ha : 31 ≤ a.val) : ∃ i, excessIndex i = a := by
    refine ⟨⟨a.val-31,by omega⟩, Fin.ext ?_⟩
    change 31 + (a.val-31) = a.val
    omega
  obtain ⟨i,hi⟩ := idx _ ((point_distant_iff hs ht _).mp uus)
  obtain ⟨j,hj⟩ := idx _ ((point_distant_iff hs ht _).mp vvs)
  obtain ⟨k,hk⟩ := idx _ ((line_distant_iff hs ht _).mp zzs)
  have hij : i ≠ j := by
    intro eq
    have e : p.symm u = p.symm v := hi.symm.trans ((congrArg excessIndex eq).trans hj)
    exact hne (p.symm.injective e)
  refine ⟨p,q,ht,i,j,k,hij,?_,?_⟩
  · simpa [tailBlock,S,hi,hk] using huz
  · simpa [tailBlock,S,hj,hk] using hvz

end Cage70.Geometry
#print axioms Cage70.Geometry.branch_after_reroot
