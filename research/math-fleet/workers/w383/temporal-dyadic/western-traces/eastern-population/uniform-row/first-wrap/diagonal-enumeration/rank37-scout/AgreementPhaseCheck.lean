prelude
import Init.Data.List.Lemmas
import Init.Omega

namespace Rule30AgreementScreen

def period : Nat := 17179869184

def phases : List Nat :=
  [0, 4, 1870659584, 7505707012, 10737418240, 12608077824, 12817793028,
   13035896832, 13463715844, 13948157956, 15032385540]

private def check : Bool :=
  phases.all fun a => phases.all fun b => phases.all fun c =>
    decide (a = b ∨ (a + c) % period ≠ (b + b) % period)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem complete_table : check = true := by decide

theorem modular_average {a b c : Nat}
    (ha : a ∈ phases) (hb : b ∈ phases) (hc : c ∈ phases)
    (heq : (a + c) % period = (b + b) % period) : a = b := by
  have q := List.all_eq_true.mp complete_table a ha
  have z := List.all_eq_true.mp q b hb
  have v := List.all_eq_true.mp z c hc
  have alternatives : a = b ∨ (a + c) % period ≠ (b + b) % period :=
    of_decide_eq_true v
  exact alternatives.resolve_right (fun h => h heq)

private theorem unchanged_mod {n d p : Nat} (hp : 0 < p)
    (h : n % p = (n + d) % p) : d % p = 0 := by
  rw [Nat.add_mod] at h
  have hn := Nat.mod_lt n hp
  have hd := Nat.mod_lt d hp
  by_cases hs : n % p + d % p < p
  · rw [Nat.mod_eq_of_lt hs] at h
    omega
  · have hle : p ≤ n % p + d % p := by omega
    have hlt : n % p + d % p - p < p := by omega
    rw [Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt hlt] at h
    omega

theorem three_half_sizes {m d : Nat}
    (h0 : m % period ∈ phases) (h1 : (m + d) % period ∈ phases)
    (h2 : (m + 2*d) % period ∈ phases) : d % period = 0 := by
  have sum_eq : (m % period + (m + 2*d) % period) % period =
      ((m + d) % period + (m + d) % period) % period := by
    calc
      _ = (m + (m + 2*d)) % period := (Nat.add_mod _ _ _).symm
      _ = ((m + d) + (m + d)) % period := by
        have e : m + (m + 2*d) = (m+d)+(m+d) := by omega
        rw [e]
      _ = _ := Nat.add_mod _ _ _
  have same := modular_average h0 h1 h2 sum_eq
  exact unchanged_mod (by decide : 0 < period) same

#print axioms complete_table
#print axioms modular_average
#print axioms three_half_sizes

end Rule30AgreementScreen
