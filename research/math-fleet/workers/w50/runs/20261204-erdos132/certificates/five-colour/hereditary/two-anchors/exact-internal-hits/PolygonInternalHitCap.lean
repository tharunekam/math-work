import CircleSpokeGrid

namespace Erdos132.PolygonInternalHitCap
open Erdos132.CircleSpokeTable Erdos132.CircleSpokeOrders Erdos132.CircleSpokeGrid
open Erdos132.CircleSpokePhysicalRows Erdos132.CircleSpokeResidues Erdos132.CircleSpokeShift
open Erdos132.CyclotomicPhysicalSpokes Erdos132.SplitCircle
open scoped Classical

/-- A checked row bounds the actual number of ordinary Euclidean old-chord spokes
to an arbitrary subset of a regular polygon. No density, ambient n, or new-label
budget is required. -/
theorem physical (s : Row) [Fact s.prime.Prime] (cert : certified s=true)
    (large : 3<s.prime) (ht : 0<s.order) (atleast : 2≤s.upper)
    {z : ℂ} (hz : IsPrimitiveRoot z s.order)
    (hg : IsPrimitiveRoot (s.generator : ZMod s.prime) s.order)
    (x : ℂ) (nc : x≠0) (oc : ‖x‖≠1) (A : Finset (Fin s.order)) :
    (A.filter (fun i=>dist x (z^i.val)∈(halfSites s.order).image
      (fun e=>dist 1 (z^e.val)))).card≤s.upper := by
  classical
  let B:=halfSites s.order
  let chordAt (e : Fin s.order):=dist 1 (z^e.val)
  let C:=B.image chordAt
  let f (i : Fin s.order):=dist x (z^i.val)
  let V:=A.filter (fun i=>f i∈C)
  change V.card≤s.upper
  by_cases few : V.card≤2
  · exact few.trans atleast
  have three : 2<V.card:=by omega
  obtain ⟨a,b,c,va,vb,vc,ab,ac,bc⟩ := Finset.two_lt_card_iff.mp three
  have pin (j : Fin s.order) (mem : j∈V) :
      ∃ e∈B, f j=chordAt e := by
    obtain ⟨e,he,eq⟩ := Finset.mem_image.mp (Finset.mem_filter.mp mem).2
    exact ⟨e,he,eq.symm⟩
  obtain ⟨d,bd,ad⟩ := pin a va
  obtain ⟨e,be,ae⟩ := pin b vb
  obtain ⟨k,bk,ak⟩ := pin c vc
  let I : Fin 3 → Fin s.order := ![a,b,c]
  let E : Fin 3 → Fin s.order := ![d,e,k]
  have inject : Function.Injective I := by
    intro u v eq
    have ba := ab.symm
    have ca := ac.symm
    have cb := bc.symm
    fin_cases u <;> fin_cases v <;> simp_all [I]
  have selected (u : Fin 3) : dist x (z^(I u).val)=dist 1 (z^(E u).val) := by
    fin_cases u
    · exact ad
    · exact ae
    · exact ak
  obtain ⟨q,noncentral,off,save,_⟩:=physical_outsider large ht hz hg.eq_orderOf.symm
    x nc oc I E inject selected
  let Bp:=B.image (fun e=>chord (root s e.val))
  have old (r : ZMod s.prime) (mem : r∈Bp) : r.val∈oldCodes s := by
    obtain ⟨b,hb,rfl⟩:=Finset.mem_image.mp mem
    exact old_code_mem s hg.pow_eq_one b.isLt (half_mem_old s ht hb)
  have incl : V⊆A.filter (fun i=>square q (root s i.val)∈Bp) := by
    intro i hi
    obtain ⟨b,hb,eq⟩:=pin i hi
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1,
      Finset.mem_image.mpr ⟨b,hb,(save i b eq).symm⟩⟩
  let d₀:=chord (root s d.val)
  have od : d₀.val∈oldCodes s:=old _ (Finset.mem_image_of_mem _ bd)
  have nz : d₀≠0 := by
    intro zero
    have vr : validParameters s=true :=
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp cert).1).1
    have no:=(Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp vr).1).2
    have mem : (0:Nat)∈oldCodes s := by simpa [zero] using od
    have yes : (oldCodes s).contains 0=true:=List.contains_iff_mem.mpr mem
    simp [yes] at no
  exact (Finset.card_le_card incl).trans ((measured_le_field_hits s q A Bp old).trans
    (arbitrary_pin s cert ht hg q a d₀ od nz (save a d ad) noncentral off))

end Erdos132.PolygonInternalHitCap
#print axioms Erdos132.PolygonInternalHitCap.physical
