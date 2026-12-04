import Lift48

namespace MO316208Lift.Q

def raw : List Edge := [(10,-2),(-3,11),(-10,18),(25,-17),(7,5),(4,8),(3,9),(0,12)]

def packet (j : Int) : List Edge := raw.map (trans (8*j))

/-- bulk k consists of k consecutive packets, starting at index zero. -/
def bulk : Nat → List Edge
  | 0 => []
  | k+1 => bulk k ++ packet k

def threshold (z : Int) : Int :=
  let r := z%48
  if r=46 then -2 else if r ∈ ([0,1,2,3,4,9,10,11,17] : List Int) then r+48 else r

def move (z : Int) : Int := if z < threshold z then z else z+48

def seams : List (Edge × List Int) := [
  ((0,12),[12,16,28,32,44,48]),
  ((4,8),[8,20,24,36,40,52]),
  ((25,-17),[31,29,43,49,7,5,19,25]),
  ((33,-9),[39,37,51,57,15,13,27,33]),
  ((41,-1),[47,45,59,65,23,21,35,41]),
  ((-10,18),[18,6,34,22,50,38]),
  ((10,-2),[-2,26,14,42,30,58])
]

def word (e : Edge) : List Int :=
  if 41 < e.1 then [] else (seams.lookup e).getD []

abbrev stretch := stretchEdge move word

set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

theorem threshold_bounds (z : Int) : -2 ≤ threshold z ∧ threshold z ≤ 65 := by
  have h₁ : 0 ≤ z%48 := Int.emod_nonneg _ (by decide)
  have h₂ : z%48 < 48 := Int.emod_lt_of_pos _ (by decide)
  simp only [threshold]
  split
  · omega
  · split
    · rename_i h
      simp at h
      omega
    · omega

theorem move_low (z : Int) (h : z< -2) : move z=z := by
  have := (threshold_bounds z).1
  simp [move,show z < threshold z by omega]

theorem move_high (z : Int) (h : 65<z) : move z=z+48 := by
  have := (threshold_bounds z).2
  simp [move,show ¬z < threshold z by omega]

private theorem raw_bounds : ∀ e ∈ raw, -17 ≤ e.1 ∧ e.1 ≤ 25 ∧ -17 ≤ e.2 ∧ e.2 ≤ 25 := by decide

/-- The 24 edges of packets 0,1,2 subdivide to all 72 edges of packets 0,...,8, with multiplicities. -/
theorem core_stretch : ((bulk 3).flatMap stretch).Perm (bulk 9) := by decide

private theorem fixed_small : ∀ i : Fin 3, ∀ e ∈ packet ((i.val:Int)-3),
    move e.1=e.1 ∧ move e.2=e.2 := by decide

theorem negative_packet_fixed (j : Int) (hj : j<0) (e : Edge) (he : e∈packet j) :
    move e.1=e.1 ∧ move e.2=e.2 := by
  by_cases h : -3 ≤ j
  · let i : Fin 3 := ⟨(j+3).toNat,by omega⟩
    have hi : (i.val:Int)-3=j := by dsimp [i]; omega
    exact fixed_small i e (hi ▸ he)
  · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
    obtain ⟨_,ha,_,hb⟩ := raw_bounds p hp
    exact ⟨move_low _ (by change 8*j+p.1< -2; omega),move_low _ (by change 8*j+p.2< -2; omega)⟩

private theorem moved_small : ∀ i : Fin 8, ∀ e ∈ packet ((i.val:Int)+3),
    move e.1=e.1+48 ∧ move e.2=e.2+48 := by decide

theorem positive_packet_moved (j : Nat) (hj : 3≤j) (e : Edge) (he : e∈packet j) :
    move e.1=e.1+48 ∧ move e.2=e.2+48 := by
  by_cases h : j<11
  · let i : Fin 8 := ⟨j-3,by omega⟩
    have hi : (i.val:Int)+3=(j:Int) := by dsimp [i]; omega
    exact moved_small i e (hi ▸ he)
  · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
    obtain ⟨ha,_,hb,_⟩ := raw_bounds p hp
    exact ⟨move_high _ (by change 65<8*(j:Int)+p.1; omega),move_high _ (by change 65<8*(j:Int)+p.2; omega)⟩

private theorem flatMap_singletons {α β : Type} (xs : List α) (f : α → List β) (g : α → β)
    (h : ∀ x∈xs, f x=[g x]) : xs.flatMap f=xs.map g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons,List.map_cons,h x (by simp),ih (by intro a ha; exact h a (by simp [ha]))]
    rfl

private theorem stretch_small : ∀ i : Fin 8,
    (packet ((i.val:Int)+3)).flatMap stretch=packet ((i.val:Int)+9) := by decide

theorem stretch_packet (j : Nat) (hj : 3≤j) :
    (packet j).flatMap stretch=packet ((j:Int)+6) := by
  by_cases h : j<11
  · let i : Fin 8 := ⟨j-3,by omega⟩
    have hi : (i.val:Int)+3=(j:Int) := by dsimp [i]; omega
    have hi' : (i.val:Int)+9=(j:Int)+6 := by omega
    simpa only [hi,hi'] using stretch_small i
  · rw [flatMap_singletons (packet j) stretch (trans 48)]
    · simp only [packet,List.map_map]
      apply List.map_congr_left
      intro p _
      change (48+(8*(j:Int)+p.1),48+(8*(j:Int)+p.2))=(8*((j:Int)+6)+p.1,8*((j:Int)+6)+p.2)
      congr 1 <;> omega
    · intro e he
      obtain ⟨ha,hb⟩ := positive_packet_moved j hj e he
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
      have lo := (raw_bounds p hp).1
      have hlarge : 41 < (trans (8*(j:Int)) p).1 := by change 41<8*(j:Int)+p.1; omega
      simp only [stretchEdge,word,if_pos hlarge,List.nil_append,walkEdges,ha,hb]
      change [(8*(j:Int)+p.1+48,8*(j:Int)+p.2+48)]=[(48+(8*(j:Int)+p.1),48+(8*(j:Int)+p.2))]
      rw [Int.add_comm (8*(j:Int)+p.1) 48,Int.add_comm (8*(j:Int)+p.2) 48]

/-- For arbitrary additional packets k, the concrete seven-seam subdivision adds exactly six packets. -/
theorem stretch_bulk (k : Nat) : ((bulk (3+k)).flatMap stretch).Perm (bulk (9+k)) := by
  induction k with
  | zero => exact core_stretch
  | succ k ih =>
    change ((bulk (3+k) ++ packet (3+k:Nat)).flatMap stretch).Perm
      (bulk (9+k) ++ packet (9+k:Nat))
    rw [List.flatMap_append,stretch_packet _ (by omega)]
    have h : (((3+k:Nat):Int)+6)=((9+k:Nat):Int) := by omega
    rw [h]
    exact ih.append_right _

#print axioms core_stretch
#print axioms negative_packet_fixed
#print axioms positive_packet_moved
#print axioms stretch_packet
#print axioms stretch_bulk

end MO316208Lift.Q
