module
prelude
public import PrefixFibonacci
public import Init.Data.Array.Lemmas
import Init.ByCases
@[expose] public section
namespace SunA154258.ConsecutiveShifts.PrefixLower
open SunA154258.HardRectangle SunA154258.QuartetCore SunA154258.ConsecutiveShifts.PrefixFibonacci

def columns : Array Nat := #[2,4,5,7,8,10,11,13,14,16]
def ind (k : Fin 10) : Nat := columns[k.val]!
def square (k : Fin 10) : Nat := (fastFib (ind k))^2

theorem columns_ok : ∀ k : Fin 10, 2 ≤ ind k ∧ fastFib (ind k)%2 = 1 ∧
    square k < fastFib 31 := by decide +kernel
theorem columns_strict : ∀ k l : Fin 10, k.val < l.val → square k < square l := by decide +kernel

def value (j : Nat) (k : Fin 10) := fastFib (j+32)+square k

theorem one_row (j : Nat) (k : Fin 10) :
    fastFib (j+32) ≤ value j k ∧ value j k < fastFib (j+33) := by
  have lo := (columns_ok k).2.2
  have m := fib_mono 31 (j+31) (by omega)
  have e := fstep (j+31)
  change fastFib (j+33) = fastFib (j+31)+fastFib (j+32) at e
  unfold value
  omega

theorem row_before {a b : Nat} (h : a < b) (k l : Fin 10) : value a k < value b l := by
  have l1 := (one_row a k).2
  have l2 := fib_mono (a+33) (b+32) (by omega)
  have l3 := (one_row b l).1
  omega

theorem injective_rows {a b : Nat} {k l : Fin 10} (e : value a k = value b l) : a=b ∧ k=l := by
  have r : a = b := by
    by_cases h : a < b
    · have h' := row_before h k l; omega
    · by_cases h' : b < a
      · have q := row_before h' l k; omega
      · omega
  subst b
  have cs : square k = square l := Nat.add_left_cancel e
  have ke : k.val = l.val := by
    by_cases lt : k.val < l.val
    · have h := columns_strict k l lt; omega
    · by_cases gt : l.val < k.val
      · have h := columns_strict l k gt; omega
      · omega
  have hkl : k = l := by
    cases k with
    | mk a ha =>
      cases l with
      | mk b hb =>
        change a = b at ke
        cases ke
        rfl
  exact ⟨rfl,hkl⟩

def code (i : Nat) : Nat := value (i/10) ⟨i%10, Nat.mod_lt _ (by decide)⟩

theorem code_injective (i j : Nat) (h : code i = code j) : i=j := by
  have q := @injective_rows (i/10) (j/10) ⟨i%10,Nat.mod_lt _ (by decide)⟩
    ⟨j%10,Nat.mod_lt _ (by decide)⟩ h
  have m := congrArg Fin.val q.2
  change i%10=j%10 at m
  omega

/-- Each code has an explicit eligible pair; its value is below F_n throughout this domain. -/
theorem code_below (n i : Nat) (hn : 64 ≤ n) (hi : i < 10*(n-32)) :
    code i < fastFib n ∧ ∃ s t, 2 ≤ s ∧ 2 ≤ t ∧ fastFib t%2 = 1 ∧ code i = fastFib s+(fastFib t)^2 := by
  let k : Fin 10 := ⟨i%10,Nat.mod_lt _ (by decide)⟩
  have less := (one_row (i/10) k).2
  have le := fib_mono (i/10+33) n (by omega)
  change value (i/10) k < fastFib n ∧ _
  exact ⟨Nat.lt_of_lt_of_le less le,i/10+32,ind k,by omega,(columns_ok k).1,(columns_ok k).2.1,rfl⟩

theorem beats_shell (n : Nat) (hn : 64 ≤ n) : 5*(n-1) < 10*(n-32) := by omega

#print axioms code_injective
#print axioms code_below
#print axioms beats_shell
end SunA154258.ConsecutiveShifts.PrefixLower
