module

prelude
public import DyadicWitnesses
import Init.RCases

@[expose] public section
namespace A154258.Multiplicity.Core

/-- Largest squared index and a bound on the largest linear index in a
periodic grid. For fixed period and seeds both bounds are affine in N. -/
def colLimit (T t₀ N : Nat) := t₀+T*(2*N+2)
def rowLimit (T s₀ t₀ N : Nat) := s₀+T*(2*colLimit T t₀ N+2)+(2*T)*N

theorem periodic_shift_grid (f : Nat → Nat) (hf : FibonacciLaws f)
    (T s₀ t₀ N : Nat) (hT : 0<T) :
    ∃ shifts : List Nat, shifts.Nodup ∧ shifts.length=N*N ∧ ∀ v ∈ shifts,
      ∃ i j : Nat, N < s₀+T*i ∧ N < t₀+T*j ∧
        1 < s₀+T*i ∧ 1 < t₀+T*j ∧ v=f (s₀+T*i)+f (t₀+T*j)^2 ∧
        v ≤ 2^(rowLimit T s₀ t₀ N+1) := by
  let U := colLimit T t₀ N
  let A := s₀+T*(2*U+2)
  let B := t₀+T*(N+2)
  let L := List.range' A N (2*T)
  let Q := List.range' B N T
  let pairs := productFamily L Q
  let value := fun a : Nat × Nat => f a.1+f a.2^2
  have col {t : Nat} (ht : t ∈ Q) : N<t ∧ 1<t ∧ t≤U ∧ ∃ j, t=t₀+T*j := by
    obtain ⟨j,hj,h⟩ := List.mem_range'.mp ht
    change t=t₀+T*(N+2)+T*j at h
    have hlow := Nat.le_mul_of_pos_left (N+2) hT
    have hhi := Nat.mul_le_mul_left T (show N+2+j≤2*N+2 by omega)
    rw [Nat.mul_add] at hhi
    exact ⟨by omega,by omega,by dsimp [U,colLimit]; omega,
      N+2+j,by rw [Nat.mul_add]; omega⟩
  have row {s : Nat} (hs : s ∈ L) :
      2*U+2≤s ∧ s≤rowLimit T s₀ t₀ N ∧ ∃ i, s=s₀+T*i := by
    obtain ⟨i,hi,h⟩ := List.mem_range'.mp hs
    change s=s₀+T*(2*U+2)+(2*T)*i at h
    have hlow := Nat.le_mul_of_pos_left (2*U+2) hT
    have hhi := Nat.mul_le_mul_left (2*T) (Nat.le_of_lt hi)
    refine ⟨by omega,by change s≤s₀+T*(2*U+2)+(2*T)*N; omega,2*U+2+2*i,?_⟩
    rw [Nat.mul_add,← Nat.mul_assoc T 2 i,Nat.mul_comm T 2]
    omega
  have spaced {s u : Nat} (hs : s ∈ L) (hu : u ∈ L) : s=u ∨ s+2≤u ∨ u+2≤s := by
    obtain ⟨i,_,hi⟩ := List.mem_range'.mp hs
    obtain ⟨j,_,hj⟩ := List.mem_range'.mp hu
    rcases Nat.lt_trichotomy i j with h|h|h
    · have he := Nat.mul_le_mul_left (2*T) (Nat.succ_le_of_lt h)
      rw [Nat.mul_succ] at he
      omega
    · subst j
      omega
    · have he := Nat.mul_le_mul_left (2*T) (Nat.succ_le_of_lt h)
      rw [Nat.mul_succ] at he
      omega
  have injective : ∀ a ∈ pairs, ∀ b ∈ pairs, value a=value b → a=b := by
    intro a ha b hb h
    obtain ⟨hsa,hta⟩ := mem_productFamily.mp ha
    obtain ⟨hsb,htb⟩ := mem_productFamily.mp hb
    obtain ⟨hla,_,_⟩ := row hsa
    obtain ⟨hlb,_,_⟩ := row hsb
    obtain ⟨_,h1a,hua,_⟩ := col hta
    obtain ⟨_,h1b,hub,_⟩ := col htb
    obtain ⟨he1,he2⟩ := equal_pair_of_separated_shifts
      (fun p q => shift_lt_next hf.mono hf.recurrence hf.double hf.pos p q) hf.strict
      (by omega : 2*a.2+1 ≤ a.1) (by omega : 2*b.2+1 ≤ b.1)
      (spaced hsa hsb) (by omega) (by omega) h
    exact Prod.ext he1 he2
  refine ⟨pairs.map value,nodup_map_of_injective_on _ (nodup_productFamily
    (List.nodup_range' (2*T) (by omega)) (List.nodup_range' T hT)) injective,?_,?_⟩
  · simp only [List.length_map,pairs,length_productFamily,L,Q,List.length_range']
  · intro v hv
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
    obtain ⟨hs,ht⟩ := mem_productFamily.mp hw
    obtain ⟨hbase,hmax,i,hi⟩ := row hs
    obtain ⟨hN,h1,hbound,j,hj⟩ := col ht
    refine ⟨i,j,by omega,by omega,by omega,by omega,by simp only [←hi,←hj,value],?_⟩
    have hf1 := Nat.le_trans (le_two_pow f hf.zero hf.one hf.recurrence w.1)
      (Nat.pow_le_pow_right (by decide : 0<2) hmax)
    have hindex : w.2*2 ≤ rowLimit T s₀ t₀ N := by omega
    have hf2 : f w.2^2 ≤ 2^rowLimit T s₀ t₀ N := by
      calc
        f w.2^2 ≤ (2^w.2)^2 := Nat.pow_le_pow_left (le_two_pow f hf.zero hf.one hf.recurrence _) 2
        _ = 2^(w.2*2) := (Nat.pow_mul ..).symm
        _ ≤ _ := Nat.pow_le_pow_right (by decide) hindex
    change f w.1+f w.2^2 ≤ _
    calc
      _ ≤ 2^rowLimit T s₀ t₀ N + 2^rowLimit T s₀ t₀ N := Nat.add_le_add hf1 hf2
      _ = _ := Eq.trans (Nat.mul_two _).symm (Nat.pow_succ 2 _).symm

end A154258.Multiplicity.Core

#print axioms A154258.Multiplicity.Core.periodic_shift_grid
