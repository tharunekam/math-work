import CyclicGapCropCore
import Mathlib.Data.Finset.Sym
import Mathlib.Data.Nat.Choose.Basic

/-! Represented distances up to H inject into the unordered pairs of gaps
whose lengths are at most H, including a repeated index for a one-gap arc. -/

namespace W91.SingerShortGapPairs

open W91.SingerCyclicLags W91.CyclicGapInterval

variable {k M : ℕ} [NeZero k] [NeZero M]

def shortIndices (p : ZMod k → ZMod M) (H : ℕ) : Finset (ZMod k) :=
  Finset.univ.filter fun i => distance p i 1 ≤ H

omit [NeZero k] in
private theorem gap_cast (p : ZMod k → ZMod M) (i : ZMod k) :
    (distance p i 1 : ZMod M) = p (i+1)-p i := by
  simp only [distance,Nat.cast_one,ZMod.natCast_zmod_val]

/-- The first and last constituent gaps both fit inside their directed arc. -/
theorem end_gaps_le {p : ZMod k → ZMod M} (hp : ordered p) {i b : ZMod k}
    {u : ℕ} (hu : 0 < u) (he : p (b+1)=p i+(u:ZMod M)) :
    distance p i 1 ≤ u ∧ distance p b 1 ≤ u := by
  constructor
  · by_contra! h
    exact (no_mark_inside hp i u hu h) ⟨b+1,he⟩
  · by_contra! h
    have hem := no_mark_inside hp b (distance p b 1-u) (by omega) (by omega)
    apply hem
    refine ⟨i,?_⟩
    rw [Nat.cast_sub h.le,gap_cast,he]
    abel

omit [NeZero M] in
private theorem cast_eq_of_lt {u v : ℕ} (hu : u < M) (hv : v < M)
    (he : (u:ZMod M)=(v:ZMod M)) : u=v := by
  have hm := (ZMod.natCast_eq_natCast_iff' u v M).mp he
  rwa [Nat.mod_eq_of_lt hu,Nat.mod_eq_of_lt hv] at hm

/-- Reversing the two endpoint gaps cannot create a different represented short length. -/
theorem reversed_arcs {p : ZMod k → ZMod M} (hp : ordered p)
    {i b : ZMod k} {u v H : ℕ} (hH : 2*H < M)
    (hu : 0<u) (huH : u≤H) (hv : 0<v) (hvH : v≤H)
    (he : p (b+1)=p i+(u:ZMod M)) (he' : p (i+1)=p b+(v:ZMod M)) : u=v := by
  have hgi := (end_gaps_le hp hu he).1
  have hgb := (end_gaps_le hp hv he').1
  have hmod : ((u+v:ℕ):ZMod M)=((distance p i 1+distance p b 1:ℕ):ZMod M) := by
    rw [Nat.cast_add,Nat.cast_add,gap_cast,gap_cast,he,he']
    abel
  have heq := cast_eq_of_lt (by omega : u+v<M)
    (by omega : distance p i 1+distance p b 1<M) hmod
  have huu : u=distance p i 1 := by omega
  have hpoint : p (b+1)=p (i+1) := by
    rw [he,huu,gap_cast]
    abel
  have hbi : b=i := add_right_cancel (label_injective hp hpoint)
  subst b
  omega

/-- Any set of represented short distances satisfies the triangular capacity bound.
A repeated pair in the symmetric square represents a one-gap arc. -/
theorem triangular {p : ZMod k → ZMod M} (hp : ordered p)
    (H : ℕ) (hH : 2*H < M)
    (hrep : ∀ d, 0<d → d≤H → ∃ i b : ZMod k, p (b+1)=p i+(d:ZMod M)) :
    H ≤ ((shortIndices p H).card+1).choose 2 := by
  classical
  let L := Finset.Icc 1 H
  have Hrep (d : ↥L) : ∃ i b : ZMod k, p (b+1)=p i+((d:ℕ):ZMod M) := by
    have hd := Finset.mem_Icc.mp d.property
    exact hrep d.val hd.1 hd.2
  choose a b hab using Hrep
  let f (d : ↥L) := Sym2.mk (a d) (b d)
  have in_short (d : ↥L) : f d ∈ (shortIndices p H).sym2 := by
    have hd := Finset.mem_Icc.mp d.property
    obtain ⟨hg,hg'⟩ := end_gaps_le hp hd.1 (hab d)
    apply Finset.mk_mem_sym2_iff.mpr
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hg.trans hd.2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hg'.trans hd.2⟩⟩
  let lift (d : ↥L) : ↥((shortIndices p H).sym2) := ⟨f d,in_short d⟩
  have hfi : Function.Injective lift := by
    intro u v he
    have hpairs : Sym2.mk (a u) (b u)=Sym2.mk (a v) (b v) := congrArg Subtype.val he
    have hu := Finset.mem_Icc.mp u.property
    have hv := Finset.mem_Icc.mp v.property
    apply Subtype.ext
    rcases Sym2.eq_iff.mp hpairs with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · have h1 := hab u
      rw [ha,hb] at h1
      exact cast_eq_of_lt (by omega) (by omega) (add_left_cancel (h1.symm.trans (hab v)))
    · have h2 := hab v
      rw [← ha,← hb] at h2
      exact reversed_arcs hp hH hu.1 hu.2 hv.1 hv.2 (hab u) h2
  have hc := Fintype.card_le_of_injective lift hfi
  simpa only [L,Fintype.card_coe,Finset.card_sym2,Nat.card_Icc,Nat.add_sub_cancel] using hc

/-- Completeness follows from saturation of the nonzero residue classes. -/
theorem all_distances {p : ZMod k → ZMod M} (hp : ordered p) (hs : IsSidon (Set.range p))
    (hk : 1 < k) (hsize : k*(k-1)=M-1) :
    ∀ d, 0<d → d<M → ∃ i b : ZMod k, p (b+1)=p i+(d:ZMod M) := by
  classical
  let f (z : ZMod k × Fin (k-1)) := distance p z.1 (z.2.val+1)
  have hi : Function.Injective f := lag_injective hp hs (k-1) (by omega)
  let A := Finset.univ.image f
  have hsub : A ⊆ Finset.Ico 1 M := by
    intro x hx
    obtain ⟨⟨i,j⟩,_,rfl⟩ := Finset.mem_image.mp hx
    have hj := j.isLt
    have hh := distance_bounds hp i (j := j.val+1) (by omega) (by omega)
    exact Finset.mem_Ico.mpr hh
  have hcard : A.card=k*(k-1) := by
    dsimp only [A]
    rw [Finset.card_image_of_injective _ hi,Finset.card_univ,Fintype.card_prod,ZMod.card,Fintype.card_fin]
  have hall : A = Finset.Ico 1 M :=
    Finset.eq_of_subset_of_card_le hsub (by rw [Nat.card_Ico,hcard,hsize])
  intro d hd hdM
  have hmem : d∈A := by rw [hall]; exact Finset.mem_Ico.mpr ⟨hd,hdM⟩
  obtain ⟨⟨i,j⟩,_,he⟩ := Finset.mem_image.mp hmem
  have hcast : (d:ZMod M)=p (i+((j.val+1:ℕ):ZMod k))-p i := by
    rw [← he]
    exact ZMod.natCast_zmod_val _
  refine ⟨i,i+(j.val:ZMod k),?_⟩
  rw [hcast,Nat.cast_add,Nat.cast_one,add_assoc,add_comm (p i),sub_add_cancel]

/-- The numerical form for a complete cyclic Sidon ruler. -/
theorem complete_triangular {p : ZMod k → ZMod M} (hp : ordered p)
    (hs : IsSidon (Set.range p)) (hk : 1 < k) (hsize : k*(k-1)=M-1)
    (H : ℕ) (hH : 2*H<M) :
    H ≤ ((shortIndices p H).card+1)*(shortIndices p H).card/2 := by
  have hh := triangular hp H hH (fun d hd hdH =>
    all_distances hp hs hk hsize d hd (by omega))
  simpa only [Nat.choose_two_right,Nat.add_sub_cancel] using hh

end W91.SingerShortGapPairs
