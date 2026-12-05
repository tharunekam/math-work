import W34UpstreamBridge
import Mathlib.Data.ZMod.Basic

/-! # Re-indexing an actual interval B3 set by a cyclic affine change of coordinates -/

namespace W34CyclicRelabel

open W34B3 W34Maximum W34UpstreamBridge

variable {P : ℕ} [NeZero P]

def relabel (u : (ZMod P)ˣ) (c : ZMod P) (a : ℕ) : ℕ :=
  ((u:ZMod P)*a+c).val+1

theorem sum_bound (v : Multiset ℕ) (N : ℕ) (h : ∀ a ∈ v, a ≤ N) :
    v.sum ≤ v.card*N := by
  induction v using Multiset.induction_on with
  | empty => simp
  | cons a v ih =>
    have ha := h a (Multiset.mem_cons_self _ _)
    have hv := ih (fun b hb => h b (Multiset.mem_cons_of_mem hb))
    simp only [Multiset.sum_cons,Multiset.card_cons,add_mul,one_mul]
    omega

theorem sum_mod (u : (ZMod P)ˣ) (c : ZMod P) (v : Multiset ℕ) :
    ((v.map (relabel u c)).sum : ZMod P) = (u:ZMod P)*v.sum + (v.card:ZMod P)*(c+1) := by
  induction v using Multiset.induction_on with
  | empty => simp
  | cons a v ih =>
    simp only [Multiset.map_cons,Multiset.sum_cons,Multiset.card_cons,Nat.cast_add,
      Nat.cast_one,relabel,ZMod.natCast_zmod_val] at ih ⊢
    rw [ih]
    ring

omit [NeZero P] in
theorem unit_cancel (u : (ZMod P)ˣ) {a b : ZMod P} (h : (u:ZMod P)*a = (u:ZMod P)*b) :
    a=b := by
  have he := congrArg (fun z : ZMod P => (↑u⁻¹:ZMod P)*z) h
  simpa only [← mul_assoc,Units.inv_mul,one_mul] using he

theorem image_isBh {A : Finset ℕ} {N r : ℕ} (hb : IsBh A r)
    (hs : A ⊆ Finset.Icc 1 N) (hP : r*N < P) (u : (ZMod P)ˣ) (c : ZMod P) :
    IsBh (A.image (relabel u c)) r := by
  intro v w hv hw hAv hAw heq
  obtain ⟨v',hV,hv'⟩ := multiset_lift_image A (relabel u c) v hAv
  obtain ⟨w',hW,hw'⟩ := multiset_lift_image A (relabel u c) w hAw
  have hcv : v'.card = r := by simpa only [← hv',Multiset.card_map] using hv
  have hcw : w'.card = r := by simpa only [← hw',Multiset.card_map] using hw
  have hvsum : v'.sum < P := lt_of_le_of_lt
    ((sum_bound v' N (fun a ha => (Finset.mem_Icc.mp (hs (hV a ha))).2)).trans_eq (by rw [hcv])) hP
  have hwsum : w'.sum < P := lt_of_le_of_lt
    ((sum_bound w' N (fun a ha => (Finset.mem_Icc.mp (hs (hW a ha))).2)).trans_eq (by rw [hcw])) hP
  have hcast := congrArg (fun n : ℕ => (n:ZMod P)) heq
  rw [← hv',← hw',sum_mod,sum_mod,hcv,hcw] at hcast
  have hval := congrArg ZMod.val (unit_cancel u (add_right_cancel hcast))
  have hsums : v'.sum = w'.sum := by
    simpa only [ZMod.val_natCast_of_lt hvsum,ZMod.val_natCast_of_lt hwsum] using hval
  exact hv'.symm.trans ((congrArg (Multiset.map (relabel u c))
    (hb v' w' hcv hcw hV hW hsums)).trans hw')

theorem injOn_relabel {A : Finset ℕ} {N : ℕ} (hs : A ⊆ Finset.Icc 1 N) (hP : N < P)
    (u : (ZMod P)ˣ) (c : ZMod P) : Set.InjOn (relabel u c) (↑A) := by
  intro a ha b hb h
  have h' := Nat.add_right_cancel (show ((u:ZMod P)*a+c).val+1=((u:ZMod P)*b+c).val+1 from h)
  have hc := congrArg (fun n : ℕ => (n:ZMod P)) h'
  simp only [ZMod.natCast_zmod_val] at hc
  have hv := congrArg ZMod.val (unit_cancel u (add_right_cancel hc))
  have ha' := lt_of_le_of_lt (Finset.mem_Icc.mp (hs ha)).2 hP
  have hb' := lt_of_le_of_lt (Finset.mem_Icc.mp (hs hb)).2 hP
  simpa only [ZMod.val_natCast_of_lt ha',ZMod.val_natCast_of_lt hb'] using hv

theorem relabeled_window_bound {A : Finset ℕ} {N L : ℕ} (hb : IsBh A 3)
    (hs : A ⊆ Finset.Icc 1 N) (hP : 3*N < P) (u : (ZMod P)ˣ) (c : ZMod P) :
    (A.filter (fun a => relabel u c a ≤ L)).card ≤ Erdos241.f L 3 := by
  let D := A.filter (fun a => relabel u c a ≤ L)
  have hDA : D ⊆ A := Finset.filter_subset _ _
  have hDI := hDA.trans hs
  have hinj := injOn_relabel hDI (show N < P by omega) u c
  have hwin : D.image (relabel u c) ⊆ Finset.Icc 1 L := by
    intro z hz
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_Icc.mpr ⟨Nat.succ_pos _,(Finset.mem_filter.mp ha).2⟩
  rw [f_eq_maxCard]
  change D.card ≤ maxCard L 3
  rw [← Finset.card_image_of_injOn hinj]
  exact card_le_maxCard hwin (image_isBh (isBh_mono_set hb hDA) hDI hP u c)

end W34CyclicRelabel
