import LimitComponentPartitions
import Mathlib.SetTheory.Cardinal.Pigeonhole
import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal

/-! # Point colorings obtained from cofinal subsets -/

namespace OrdinalRay

open Cardinal Ordinal Set SimpleGraph
open scoped Cardinal

/-- Color each point by the least member of a fixed cofinal subset above it.
At a limit, every fiber is bounded and the type of an injective transversal
is at most the type of the cofinal set. -/
theorem cofinal_interval_coloring {V : Type} [LinearOrder V] [WellFoundedLT V] [NoMaxOrder V]
    {C : Set V} (cofinal : IsCofinal C) : ∃ c : V → C, Monotone c ∧
      (∀ i, typeLT {x | c x = i} < typeLT V) ∧
      ∀ T : Set V, Set.InjOn c T → typeLT T ≤ typeLT C := by
  classical
  have pick (x : V) : ∃ i : C, x ≤ i.val ∧ ∀ j : C, x ≤ j.val → i ≤ j := by
    obtain ⟨y,hy,xy⟩ := cofinal x
    obtain ⟨i,hi,least⟩ := wellFounded_lt.has_min ({j : C | x ≤ j.val} : Set C) ⟨⟨y,hy⟩,xy⟩
    exact ⟨i,hi,fun j hj => le_of_not_gt (least j hj)⟩
  choose c cover least using pick
  have mono : Monotone c := fun x y xy => least x (c y) (xy.trans (cover y))
  refine ⟨c,mono,?_,?_⟩
  · intro i
    obtain ⟨v,hv⟩ := exists_gt i.val
    have sub : {x | c x = i} ⊆ Set.Iio v := fun x eq => (show x ≤ i.val from eq ▸ cover x).trans_lt hv
    apply (OMA.Erdos601EHM.typeLT_mono_subset sub).trans_lt
    exact (Ordinal.type_Iio_lt v).trans_lt (Ordinal.typein_lt_type _ _)
  · intro T inj
    apply OMA.Erdos601EHM.typeLT_le_of_strictMono (f := fun x : T => c x.val)
    intro x y xy
    exact lt_of_le_of_ne (mono xy.le) (fun eq => xy.ne (Subtype.ext (inj x.property y.property eq)))

theorem canonical_points_force_full_cofinality {α : Ordinal.{0}} (lim : Order.IsSuccPrelimit α)
    (good : CanonicalPointPartition α) : α.cof.ord = α := by
  classical
  let : NoMaxOrder α.ToType := Ordinal.isSuccPrelimit_type_lt_iff.mp (by simpa only [Ordinal.type_toType] using lim)
  obtain ⟨C,cofinal,typeC⟩ := Ordinal.exists_ord_cof_eq α.ToType
  obtain ⟨c,_,small,transversals⟩ := cofinal_interval_coloring cofinal
  obtain ⟨T,full,one | inj⟩ := good C c
  · obtain ⟨i,mono⟩ := one
    have sub : T ⊆ {x | c x = i} := fun x hx => mono x hx
    have lt := (OMA.Erdos601EHM.typeLT_mono_subset sub).trans_lt (small i)
    rw [full,Ordinal.type_toType] at lt
    exact lt.false.elim
  · apply (Ordinal.ord_cof_le α).antisymm
    have le := transversals T inj
    rwa [full,typeC,Ordinal.cof_toType] at le

/-- When the initial ordinal has full infinite cofinality, either the color
range supplies a full transversal or one color already has full size. -/
theorem canonical_points_of_regular_initial (κ : Cardinal.{0}) (inf : ℵ₀ ≤ κ)
    (regular : κ.ord.cof = κ) : CanonicalPointPartition κ.ord := by
  classical
  intro I c
  let X := κ.ord.ToType
  let R := Set.range c
  let colors (x : X) : R := ⟨c x,x,rfl⟩
  have size : #X = κ := by simp [X]
  have full (T : Set X) (large : κ ≤ #T) : typeLT T = κ.ord := by
    exact ((Ordinal.type_set_le T).trans_eq (Ordinal.type_toType _)).antisymm (Cardinal.ord_le.mpr large)
  by_cases few : #R < κ
  · obtain ⟨i,eq⟩ := Cardinal.infinite_pigeonhole colors (by simpa only [size] using inf) (by simpa only [size,regular] using few)
    let T := colors ⁻¹' ({i} : Set R)
    refine ⟨T,full T (by simpa only [size] using eq.ge),Or.inl ⟨i.val,?_⟩⟩
    intro x hx
    exact congrArg Subtype.val (show colors x = i from hx)
  · let rep (i : R) : X := i.property.choose
    have hit (i : R) : c (rep i) = i.val := i.property.choose_spec
    let T := Set.range rep
    have inj : Function.Injective rep := fun i j eq => Subtype.ext ((hit i).symm.trans ((congrArg c eq).trans (hit j)))
    have big : κ ≤ #T := (le_of_not_gt few).trans_eq (by simpa only [T,Cardinal.lift_id] using (Cardinal.mk_range_eq_of_injective inj).symm)
    refine ⟨T,full T big,Or.inr ?_⟩
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ eq
    exact congrArg rep (Subtype.ext ((hit i).symm.trans (eq.trans (hit j))))

/-- Exact classification of the constant-or-injective point relation at
all nonzero limits. It holds precisely on regular initial ordinals. -/
theorem canonical_points_iff_full_cofinality {α : Ordinal.{0}} (lim : Order.IsSuccLimit α) :
    CanonicalPointPartition α ↔ α.cof.ord = α := by
  refine ⟨canonical_points_force_full_cofinality lim.isSuccPrelimit,?_⟩
  intro eq
  let : NoMaxOrder α.ToType := Ordinal.isSuccPrelimit_type_lt_iff.mp (by simpa only [Ordinal.type_toType] using lim.isSuccPrelimit)
  have : Nonempty α.ToType := ⟨Ordinal.enum (fun x y : α.ToType => x < y) ⟨0,by change 0 < typeLT α.ToType; rw [Ordinal.type_toType]; exact lim.bot_lt⟩⟩
  have inf : ℵ₀ ≤ α.cof := by simpa only [Ordinal.cof_toType] using (show ℵ₀ ≤ Order.cof α.ToType from Order.aleph0_le_cof (α := α.ToType))
  have good := canonical_points_of_regular_initial α.cof inf (Ordinal.cof_ord_cof α)
  rwa [eq] at good

end OrdinalRay

#print axioms OrdinalRay.cofinal_interval_coloring
#print axioms OrdinalRay.canonical_points_force_full_cofinality
#print axioms OrdinalRay.canonical_points_of_regular_initial
#print axioms OrdinalRay.canonical_points_iff_full_cofinality
