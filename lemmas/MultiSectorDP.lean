import Init

namespace MultiSectorDP

/-- Least nonnegative residue forced by a positive sector weight. -/
def cost (w : Nat) : Nat := (419 * w) % 702

/-- Lower bounds for an exact sector count and an upper bound on total weight.
The entries 10000 correspond to infeasible states with more sectors than weight. -/
private def bounds : Array (Array Nat) := #[
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[10000, 419, 136, 136, 136, 136, 136, 125, 125, 125, 125, 125, 114, 114, 114, 114, 114],
  #[10000, 10000, 838, 555, 272, 272, 272, 272, 272, 261, 261, 261, 261, 261, 250, 250, 250],
  #[10000, 10000, 10000, 1257, 974, 691, 408, 408, 408, 408, 408, 397, 397, 397, 397, 397, 386],
  #[10000, 10000, 10000, 10000, 1676, 1393, 1110, 827, 544, 544, 544, 544, 544, 533, 533, 533, 533],
  #[10000, 10000, 10000, 10000, 10000, 2095, 1812, 1529, 1246, 963, 680, 680, 680, 680, 680, 669, 669],
  #[10000, 10000, 10000, 10000, 10000, 10000, 2514, 2231, 1948, 1665, 1382, 1099, 816, 816, 816, 816, 816],
  #[10000, 10000, 10000, 10000, 10000, 10000, 10000, 2933, 2650, 2367, 2084, 1801, 1518, 1235, 952, 952, 952],
  #[10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 3352, 3069, 2786, 2503, 2220, 1937, 1654, 1371, 1088],
  #[10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 3771, 3488, 3205, 2922, 2639, 2356, 2073, 1790],
  #[10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 4190, 3907, 3624, 3341, 3058, 2775, 2492],
  #[10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 4609, 4326, 4043, 3760, 3477, 3194],
  #[10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 5028, 4745, 4462, 4179, 3896],
  #[10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 5447, 5164, 4881, 4598],
  #[10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 5866, 5583, 5300],
  #[10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 6285, 6002],
  #[10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 6704]
]

def minCost (r b : Nat) : Nat := ((bounds[r]?).getD #[])[b]?.getD 0

private theorem table_step : ∀ i b w : Fin 17, i.val < 16 → 0 < w.val → w.val ≤ b.val →
    minCost (i.val+1) b.val ≤ cost w.val + minCost i.val (b.val-w.val) := by
  decide +kernel

private theorem table_zero : ∀ b : Fin 17, minCost 0 b.val = 0 := by decide +kernel

private theorem length_le_sum (ws : List Nat) (hpos : ∀ w ∈ ws, 0 < w) : ws.length ≤ ws.sum := by
  induction ws with
  | nil => simp
  | cons t ts ih =>
    have ht := hpos t (List.mem_cons_self ..)
    have hs := ih (fun j hj => hpos j (List.mem_cons_of_mem _ hj))
    simp only [List.length_cons, List.sum_cons]
    omega

/-- The Bellman certificate bounds every list of positive weights under its budget. -/
theorem weight_list_bound (ws : List Nat) (b : Nat) (hb : b ≤ 16)
    (hpos : ∀ w ∈ ws, 0 < w) (hbudget : ws.sum ≤ b) :
    minCost ws.length b ≤ (ws.map cost).sum := by
  induction ws generalizing b with
  | nil =>
    have hz := table_zero ⟨b, by omega⟩
    simpa using (Nat.le_of_eq hz)
  | cons w ws ih =>
    have hw := hpos w (List.mem_cons_self ..)
    have htail : ∀ t ∈ ws, 0 < t := fun t ht => hpos t (List.mem_cons_of_mem _ ht)
    simp only [List.sum_cons] at hbudget
    have hlen := length_le_sum ws htail
    have hrec := ih (b-w) (by omega) htail (by omega)
    have hs := table_step ⟨ws.length,by omega⟩ ⟨b,by omega⟩ ⟨w,by omega⟩
        (by change ws.length < 16; omega) hw (by change w ≤ b; omega)
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    exact Nat.le_trans hs (Nat.add_le_add_left hrec (cost w))

/-- Apply the finite bound to sector pairs (deficit, weight). -/
theorem sector_bound (sectors : List (Nat × Nat)) (b : Nat) (hb : b ≤ 16)
    (hpos : ∀ s ∈ sectors, 0 < s.2) (hbudget : (sectors.map Prod.snd).sum ≤ b)
    (hcost : ∀ s ∈ sectors, cost s.2 ≤ s.1) :
    minCost sectors.length b ≤ (sectors.map Prod.fst).sum := by
  have hw := weight_list_bound (sectors.map Prod.snd) b hb (by
    intro w hw
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hw
    exact hpos s hs) hbudget
  simp only [List.length_map] at hw
  apply Nat.le_trans hw
  clear hw hpos hbudget
  induction sectors with
  | nil => simp
  | cons s ss ih =>
    have hs := hcost s (List.mem_cons_self ..)
    have ht := ih (fun t ht => hcost t (List.mem_cons_of_mem _ ht))
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add hs ht

end MultiSectorDP
