import FleetHelpers.WordFamilyCheck

namespace FleetHelpers.RosterAlignment

def Related (n : Nat) (targets : List Nat) (b : Nat) : Prop :=
  ∃ (index c word : Nat), targets[index]? = some c ∧
    (b = c ∨ WordRelabel.familyCheck n b c word = true)

def Aligned (n : Nat) (source targets : List Nat) : Prop :=
  ∀ b ∈ source, Related n targets b

theorem nil (n : Nat) (targets : List Nat) : Aligned n [] targets := by
  intro b h
  exact (List.not_mem_nil h).elim

theorem cons {n b : Nat} {bs ts : List Nat} (r : Related n ts b) (rs : Aligned n bs ts) :
    Aligned n (b::bs) ts := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | later
  · exact r
  · exact rs x later

theorem join {n : Nat} {xs ys ts : List Nat} (l : Aligned n xs ts) (r : Aligned n ys ts) :
    Aligned n (xs++ys) ts := by
  intro b hb
  exact (List.mem_append.mp hb).elim (l b) (r b)

end FleetHelpers.RosterAlignment
