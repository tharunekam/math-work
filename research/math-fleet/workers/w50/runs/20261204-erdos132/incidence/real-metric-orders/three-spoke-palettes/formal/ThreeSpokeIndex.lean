import ThreeSpokeProfiles

namespace Erdos132.ThreeSpokeScreen
open Erdos132.ThreeSpokeProfiles

def digit (n : ℕ) : Fin 3 := ⟨n%3,Nat.mod_lt _ (by decide)⟩
def decode (n : ℕ) : Code := (digit (n/9),digit (n/3),digit n)
def index (p : Code) : ℕ := 9*p.1.val+3*p.2.1.val+p.2.2.val

theorem decode_index (p : Code) : decode (index p)=p := by
  obtain ⟨a,b,c⟩ := p
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

theorem index_lt (p : Code) : index p<27 := by
  obtain ⟨a,b,c⟩ := p
  have := a.isLt
  have := b.isLt
  have := c.isLt
  change 9*a.val+3*b.val+c.val<27
  omega

theorem index_inj : Function.Injective index := fun p q h =>
  (decode_index p).symm.trans ((congrArg decode h).trans (decode_index q))

end Erdos132.ThreeSpokeScreen
