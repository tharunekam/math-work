import Lift48

namespace MO316208Lift

set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

def fresh : List Int := seams.flatMap Prod.snd

theorem fresh_nodup : fresh.Nodup := by decide
theorem fresh_length : fresh.length=48 := by decide

private theorem fresh_residues : ∀ i : Fin 48, threshold (i.val:Int)∈fresh := by decide
private theorem fresh_values : ∀ x∈fresh, x=threshold x := by decide

theorem threshold_congr {x y : Int} (h : x%48=y%48) : threshold x=threshold y := by
  simp only [threshold,h]

theorem threshold_mod (z : Int) : threshold z%48=z%48 := by
  simp only [threshold]
  split <;> omega

theorem mem_fresh (z : Int) : z∈fresh ↔ z=threshold z := by
  refine ⟨fresh_values z,fun hz => ?_⟩
  let i : Fin 48 := ⟨(z%48).toNat,by omega⟩
  have hi : (i.val:Int)%48=z%48 := by dsimp [i]; omega
  have e := threshold_congr hi
  exact hz ▸ e ▸ fresh_residues i

theorem move_mod (z : Int) : move z%48=z%48 := by
  unfold move
  split <;> omega

theorem move_inj {x y : Int} (h : move x=move y) : x=y := by
  have hm : x%48=y%48 := (move_mod x).symm.trans (h ▸ move_mod y)
  have hw := threshold_congr hm
  unfold move at h
  split at h <;> split at h <;> omega

theorem move_not_fresh (z : Int) : move z ∉ fresh := by
  rw [mem_fresh,threshold_congr (move_mod z)]
  unfold move
  split <;> omega

/-- The old integer interval is mapped onto the new interval minus the 48 fresh labels. -/
theorem move_interval (l u z : Int) (hl : l≤0) (hu : 15≤u) :
    (∃ x, (l≤x ∧ x≤u) ∧ move x=z) ↔ (l≤z ∧ z≤u+48) ∧ z∉fresh := by
  constructor
  · rintro ⟨x,⟨hx,hx'⟩,rfl⟩
    refine ⟨?_,move_not_fresh x⟩
    unfold move
    split <;> omega
  · rintro ⟨⟨hz,hz'⟩,hf⟩
    rw [mem_fresh] at hf
    obtain ⟨hw,hw'⟩ := threshold_bounds z
    have hm := threshold_mod z
    by_cases h : z<threshold z
    · refine ⟨z,⟨hz,by omega⟩,?_⟩
      simp [move,h]
    · have h' : threshold z≤z-48 := by omega
      have hh : threshold (z-48)=threshold z := threshold_congr (by omega)
      refine ⟨z-48,⟨by omega,by omega⟩,?_⟩
      simp only [move,hh,if_neg (by omega : ¬z-48<threshold z)]
      omega

/-- A consecutive interval of signed coordinates, with a natural number of vertices. -/
def intRange (l : Int) (size : Nat) : List Int := (List.range size).map (fun (i : Nat) => l+(i:Int))

theorem mem_intRange (l : Int) (size : Nat) (x : Int) :
    x∈intRange l size ↔ l≤x ∧ x<l+(size:Int) := by
  simp only [intRange,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨_,_,rfl⟩; omega
  · rintro ⟨_,_⟩
    exact ⟨(x-l).toNat,by omega,by omega⟩

private theorem map_nodup {α β : Type} {f : α → β} {xs : List α} (hn : xs.Nodup)
    (hf : ∀ x y, f x=f y → x=y) : (xs.map f).Nodup :=
  List.Pairwise.map f (fun a b hn eq => hn (hf a b eq)) hn

theorem intRange_nodup (l : Int) (k : Nat) : (intRange l k).Nodup :=
  map_nodup List.nodup_range (fun a b h => by change l+(a:Int)=l+(b:Int) at h; omega)

theorem range_subdivision (l : Int) (k : Nat) (hl : l≤0) (hu : 16≤l+(k:Int)) :
    (((intRange l k).map move) ++ fresh).Perm (intRange l (k+48)) := by
  have hn : (((intRange l k).map move) ++ fresh).Nodup := by
    refine List.nodup_append.mpr ⟨map_nodup (intRange_nodup l k) (fun _ _ => move_inj),
      fresh_nodup,?_⟩
    intro a ha b hb eq
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
    exact move_not_fresh x (eq ▸ hb)
  apply (List.perm_ext_iff_of_nodup hn (intRange_nodup l (k+48))).mpr
  intro z
  rw [List.mem_append,List.mem_map,mem_intRange]
  have h := move_interval l (l+(k:Int)-1) z hl (by omega)
  have iff_source : (∃ a, a∈intRange l k ∧ move a=z) ↔
      ((l≤z ∧ z≤l+(k:Int)-1+48) ∧ z∉fresh) := by
    rw [← h]
    simp only [mem_intRange]
    constructor <;> rintro ⟨x,⟨hx,hx'⟩,e⟩ <;> exact ⟨x,⟨hx,by omega⟩,e⟩
  rw [iff_source]
  by_cases hz : z∈fresh
  · obtain ⟨hw,hw'⟩ := threshold_bounds z
    have hval := (mem_fresh z).mp hz
    simp only [hz,not_true_eq_false,and_false,false_or,true_iff]
    omega
  · simp only [hz,not_false_eq_true,and_true,or_false]
    omega

private theorem late_words_small : ∀ i : Fin 7, ∀ e∈packet ((i.val:Int)+3),word e=[] := by decide

theorem late_words_empty (j : Nat) (hj : 3≤j) : (packet j).flatMap word=[] := by
  apply List.flatMap_eq_nil_iff.mpr
  intro e he
  by_cases h : j<10
  · let i : Fin 7 := ⟨j-3,by omega⟩
    have hi : (i.val:Int)+3=(j:Int) := by dsimp [i]; omega
    exact late_words_small i e (hi ▸ he)
  · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
    have bounds : ∀ a∈raw, -13 ≤ a.1 := by decide
    have hb := bounds p hp
    have hlarge : 30 < (trans (8*(j:Int)) p).1 := by change 30<8*(j:Int)+p.1; omega
    exact if_pos hlarge

theorem all_fresh_used (k : Nat) : ((bulk (3+k)).flatMap word).Perm fresh := by
  induction k with
  | zero => decide
  | succ k ih =>
    change ((bulk (3+k) ++ packet (3+k:Nat)).flatMap word).Perm fresh
    rw [List.flatMap_append,late_words_empty _ (by omega),List.append_nil]
    exact ih

#print axioms move_interval
#print axioms range_subdivision
#print axioms all_fresh_used

end MO316208Lift
