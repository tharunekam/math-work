import Labels

/-! A closed parallel refutation contradicts any consistent modeled terminal. -/
namespace W40BitRoute

def route (k : Circuit) : List Stage := (1,k.negative) :: k.ascending

structure Layout (k : Circuit) (labels : List Nat) : Prop where
  descending : k.descending = k.ascending.reverse
  switches : ∀ s ∈ route k, legal s
  copies : ∀ s ∈ k.copies, copyTest (moved (route k) labels) s = true

abbrev At (meaning : List Bool → Prop) (labels : List Nat) (i : Nat) :=
  meaning (signature labels i)

theorem from_ports {k : Circuit} {labels : List Nat} (l : Layout k labels)
    {meaning : List Bool → Prop} {x : Nat} (v : Valid (At meaning labels) x) :
    Valid (At meaning (moved (route k) labels)) (forward k.ascending (swapSigns x k.negative)) := by
  have ok := l.switches (1,k.negative) (List.mem_cons_self ..)
  rw [swap_eq ok]
  exact transfer labels (route k) l.switches v

theorem to_ports {k : Circuit} {labels : List Nat} (l : Layout k labels)
    {meaning : List Bool → Prop} {x : Nat} (v : Valid (At meaning (moved (route k) labels)) x)
    (pad : Valid (At meaning labels) k.padding) : Valid (At meaning labels) (ports k x) := by
  have sok := l.switches (1,k.negative) (List.mem_cons_self ..)
  have r := transfer (moved (route k) labels) (route k).reverse
    (fun s hs => l.switches s (List.mem_reverse.mp hs)) (meaning := meaning) v
  rw [moved_back _ l.switches] at r
  apply valid_or _ pad
  rw [swap_eq sok, l.descending]
  simpa only [route,List.reverse_cons,forward_append,forward,List.foldl_append,List.foldl_cons,List.foldl_nil] using r

theorem next_valid {k : Circuit} {labels : List Nat} (l : Layout k labels)
    {meaning : List Bool → Prop} {x : Nat} (v : Valid (At meaning (moved (route k) labels)) x)
    (pad : Valid (At meaning labels) k.padding)
    (gates : ∀ i, k.starts.testBit i = true → Gates (At meaning labels) i) :
    Valid (At meaning (moved (route k) labels)) (next k x) := by
  have sent := from_ports l (force_valid k (to_ports l v pad) gates)
  have links := fun s hs => copy_links _ s (l.copies s hs) meaning
  exact valid_or v (spread_valid _ links (collect_valid _ links sent))

theorem refutes {k : Circuit} {labels : List Nat} (l : Layout k labels)
    {meaning : List Bool → Prop} {width rows lane : Nat} (within : lane < rows)
    (pad : Valid (At meaning labels) k.padding)
    (gates : ∀ i, k.starts.testBit i = true → Gates (At meaning labels) i)
    (model : ∀ i, lane*width ≤ i → i < lane*width+width → k.starts.testBit i = true →
      Satisfied (At meaning labels) i)
    {state : Nat} (initial : Valid (At meaning (moved (route k) labels)) state)
    {iterations : Nat} (check : run k width rows iterations state = true) : False := by
  induction iterations generalizing state with
  | zero =>
    obtain ⟨j,bound,hit⟩ := hit_lane width rows (conflicts k state) lane check within
    have active : k.starts.testBit (lane*width+j) = true :=
      (Bool.and_eq_true_iff.mp ((Nat.testBit_and _ k.starts _) ▸ hit)).2
    have no := no_conflict_at k (to_ports l initial pad) _ (model _ (by omega) (by omega) active)
    rw [no] at hit
    contradiction
  | succ n ih => exact ih (next_valid l initial pad gates) check

end W40BitRoute
#print axioms W40BitRoute.refutes
