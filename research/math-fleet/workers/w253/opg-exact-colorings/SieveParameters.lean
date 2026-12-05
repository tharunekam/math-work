import ShortSieve
import Exclusions

namespace OMA.EricksonBoundary

structure SieveParameters (p N : Nat) where
  M : Nat
  k : Nat
  Q : Fin k → Nat
  positive : 0 < M
  coprime : p.Coprime M
  budget : (k+1)*M ≤ N
  prime : ∀ i, (Q i).Prime
  size : ∀ i, k+1 ≤ Q i
  fresh : ∀ i, ¬Q i ∣ p
  covers : ∀ q : Fin p, q.val.Prime → q.val ∣ M ∨ ∃ i, Q i=q.val

theorem sifted_markers {p N : Nat} (cfg : SieveParameters p N) (r m : Nat) :
    ∃ h < N, ∀ q < p, q.Prime → ¬Nat.ModEq q (r+p*h+1) m := by
  obtain ⟨h,hlt,base,avoid⟩ :=
    sieve_candidates cfg.positive cfg.coprime cfg.Q cfg.prime cfg.size cfg.fresh r m
  refine ⟨h,lt_of_lt_of_le hlt cfg.budget,?_⟩
  intro q small prime
  by_cases divides : q ∣ cfg.M
  · exact common_safe prime divides base
  obtain ⟨j,eq⟩ := (cfg.covers ⟨q,small⟩ prime).resolve_left divides
  have hm : ¬cfg.Q j ∣ cfg.M := by simpa only [eq] using divides
  simpa only [eq] using avoid j hm

def configuration3 : SieveParameters 3 4 where
  M := 2
  k := 0
  Q := fun _ => 0
  positive := by decide
  coprime := by decide
  budget := by decide
  prime := by decide
  size := by decide
  fresh := by decide
  covers := by decide

def configuration5 : SieveParameters 5 12 where
  M := 6
  k := 0
  Q := fun _ => 0
  positive := by decide
  coprime := by decide
  budget := by decide
  prime := by decide
  size := by decide
  fresh := by decide
  covers := by decide

def configuration7 : SieveParameters 7 32 where
  M := 6
  k := 1
  Q := ![5]
  positive := by decide
  coprime := by decide
  budget := by decide
  prime := by decide
  size := by decide
  fresh := by decide
  covers := by decide

def configuration11 : SieveParameters 11 80 where
  M := 6
  k := 2
  Q := ![5, 7]
  positive := by decide
  coprime := by decide
  budget := by decide
  prime := by decide
  size := by decide
  fresh := by decide
  covers := by decide

def configuration13 : SieveParameters 13 192 where
  M := 6
  k := 3
  Q := ![5, 7, 11]
  positive := by decide
  coprime := by decide
  budget := by decide
  prime := by decide
  size := by decide
  fresh := by decide
  covers := by decide

def configuration17 : SieveParameters 17 448 where
  M := 6
  k := 4
  Q := ![5, 7, 11, 13]
  positive := by decide
  coprime := by decide
  budget := by decide
  prime := by decide
  size := by decide
  fresh := by decide
  covers := by decide

def configuration19 : SieveParameters 19 1024 where
  M := 30
  k := 4
  Q := ![7, 11, 13, 17]
  positive := by decide
  coprime := by decide
  budget := by decide
  prime := by decide
  size := by decide
  fresh := by decide
  covers := by decide

def configuration23 : SieveParameters 23 2304 where
  M := 210
  k := 4
  Q := ![11, 13, 17, 19]
  positive := by decide
  coprime := by decide
  budget := by decide
  prime := by decide
  size := by decide
  fresh := by decide
  covers := by decide

#print axioms sifted_markers
end OMA.EricksonBoundary
