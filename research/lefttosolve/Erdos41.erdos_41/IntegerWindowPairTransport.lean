module
prelude
public import SelectedPairTransport
public import Init.Data.Nat.Div.Lemmas

@[expose] public section
namespace Erdos41.IntegerWindowPairTransport
open UncoloredShift PairBinTransport SelectedPairTransport

structure Window where
  start : Nat
  length : Nat

def sites : List Window → Nat
  | [] => 0
  | w::ws => w.length+sites ws

def ceilWidth (m L : Nat) := (L-1)/m+1

theorem width_bounds (m L : Nat) (hm : 0<m) (hL : 0<L) :
    0<ceilWidth m L ∧ m*(ceilWidth m L-1)≤L ∧ L≤m*ceilWidth m L := by
  have floor := Nat.div_mul_le_self (L-1) m
  have rest := Nat.mod_lt (L-1) hm
  have exact := Nat.mod_add_div (L-1) m
  unfold ceilWidth
  refine ⟨Nat.zero_lt_succ _,?_,?_⟩
  · simp only [Nat.add_sub_cancel]
    rw [Nat.mul_comm]
    exact Nat.le_trans floor (Nat.sub_le ..)
  · rw [Nat.mul_add,Nat.mul_one]
    omega

noncomputable def binIds (w : Window) (H : Nat) :=
  (List.range (w.length/H+2)).map (fun j => w.start/H+j)

private theorem point_covered (w : Window) (H x : Nat) (pos : 0<H)
    (lo : w.start≤x) (hi : x<w.start+w.length) : x/H∈binIds w H := by
  have left := Nat.div_le_div lo (Nat.le_refl H) (by omega)
  have right := Nat.div_le_div (Nat.le_of_lt hi) (Nat.le_refl H) (by omega)
  rw [Nat.add_div pos] at right
  apply List.mem_map.mpr
  refine ⟨x/H-w.start/H,List.mem_range.mpr ?_,by omega⟩
  split at right <;> omega

private theorem all_bins (ws : List Window) (H : Nat) :
    (ws.flatMap (fun w => binIds w H)).length≤sites ws/H+2*ws.length := by
  induction ws with
  | nil => simp [sites]
  | cons w ws ih =>
    have add := Nat.div_add_div_le_add_div (x:=w.length) (y:=sites ws) (z:=H)
    simp only [List.flatMap_cons,List.length_append,List.length_cons,sites,Nat.mul_add,Nat.mul_one]
    change (List.map _ (List.range (w.length/H+2))).length+_≤_
    rw [List.length_map,List.length_range]
    omega

/-- Every occupied global H-bin can be assigned one covered site.
Counting all H-bins touched by the windows gives the exact factor three. -/
theorem occupied_bins (ws : List Window) (ids : List Nat) (H : Nat)
    (distinct : ids.Nodup) (positive : 0<H) (large : sites ws≤ws.length*H)
    (used : ∀j∈ids,∃w∈ws,∃x,w.start≤x ∧ x<w.start+w.length ∧ x/H=j) :
    ids.length≤3*ws.length := by
  have cover : ids⊆ws.flatMap (fun w => binIds w H) := by
    intro j hj
    obtain ⟨w,hw,x,lo,hi,rfl⟩ := used j hj
    exact List.mem_flatMap.mpr ⟨w,hw,point_covered w H x positive lo hi⟩
  have total := Nat.le_trans (distinct.length_le_of_subset cover) (all_bins ws H)
  have div := Nat.div_le_div large (Nat.le_refl H) (by omega)
  rw [Nat.mul_div_cancel _ positive] at div
  omega

/-- The M² ≤ 3mM + 6tL union estimate with actual finite integer
windows, true unordered pair representatives and exact ceil(L/m) bins. -/
theorem integer_windows (vertices : List Nat)
    (uniq : ListTripleBridge.Unique (fun x => x∈vertices)) (ws : List Window)
    (blocks : List (Nat × List Pair)) (H : Nat) (width : H=ceilWidth ws.length (sites ws))
    (nonempty : 0<ws.length) (nonzero : 0<sites ws)
    (uniqueIds : (blocks.map Prod.fst).Nodup) (nd : (blocks.map Prod.snd).flatten.Nodup)
    (supported : ∀b∈blocks,∀p∈b.2,p.valid (fun x => x∈vertices))
    (ordered : ∀b∈blocks,b.2.Pairwise (fun p q => value q<value p ∧ value p<value q+H))
    (used : ∀b∈blocks,∃p∈b.2,∃w∈ws,w.start≤value p ∧ value p<w.start+w.length ∧ value p/H=b.1) :
    (blocks.map Prod.snd).flatten.length*(blocks.map Prod.snd).flatten.length≤
      3*ws.length*(blocks.map Prod.snd).flatten.length+6*sites ws*vertices.length := by
  have hw := width_bounds ws.length (sites ws) nonempty nonzero
  rw [←width] at hw
  have num := occupied_bins ws (blocks.map Prod.fst) H uniqueIds hw.1 hw.2.2 (by
    intro j hj
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hj
    obtain ⟨p,_,w,hw',lo,hi,eq⟩ := used b hb
    exact ⟨w,hw',value p,lo,hi,eq⟩)
  rw [List.length_map] at num
  apply selected_union vertices uniq H ws.length (sites ws) (blocks.map Prod.snd) nd
  · intro b hb
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hb
    exact supported q hq
  · intro b hb
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hb
    exact ordered q hq
  · simpa only [List.length_map] using num
  · exact hw.2.1

end Erdos41.IntegerWindowPairTransport
#print axioms Erdos41.IntegerWindowPairTransport.width_bounds
#print axioms Erdos41.IntegerWindowPairTransport.occupied_bins
#print axioms Erdos41.IntegerWindowPairTransport.integer_windows
