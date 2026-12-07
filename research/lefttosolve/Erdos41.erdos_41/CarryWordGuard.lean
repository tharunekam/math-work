module
prelude
public import FixedTotalCarries
public import Init.Data.Int.Lemmas
public import Init.Data.List.Lemmas

@[expose] public section
namespace Erdos41.CarryWordGuard

def bit : Bool → Int | false => 0 | true => 1
def sign : Bool → Int | false => 1 | true => -1
def dist (a b : Bool) : Int := if a=b then 0 else 1
def delta (x : Bool × Bool) : Int := bit x.1 - bit x.2
def mismatch (x : Bool × Bool) : Int := dist x.1 x.2

/-- The sign is fixed by the proposed outgoing bit, including at a switch. -/
theorem guard_column (p : Int) (hp : 2≤p) (old new : Bool × Bool) :
    2*mismatch new - mismatch old ≤ sign new.2 * (p*delta new-delta old) := by
  rcases old with ⟨a,b⟩
  rcases new with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [mismatch,dist,sign,delta,bit] <;> omega

def total (p : Int) (prev : Bool × Bool) : List (Bool × Bool) → Int
  | [] => 0
  | s::rest => sign s.2*(p*delta s-delta prev) + total p s rest

def changes : List (Bool × Bool) → Int
  | [] => 0
  | s::rest => mismatch s + changes rest

theorem bound (p : Int) (hp : 2≤p) (prev : Bool × Bool) (cols : List (Bool × Bool)) :
    changes cols - mismatch prev ≤ total p prev cols := by
  induction cols generalizing prev with
  | nil =>
    rcases prev with ⟨a,b⟩
    cases a <;> cases b <;> simp [changes,total,mismatch,dist]
  | cons s rest ih =>
    have step := guard_column p hp prev s
    have tail := ih s
    simp only [changes,total]
    omega

theorem nonneg (cols : List (Bool × Bool)) : 0≤changes cols := by
  induction cols with
  | nil => decide
  | cons s rest ih =>
    rcases s with ⟨a,b⟩
    cases a <;> cases b <;> simp [changes,mismatch,dist] <;> omega

theorem exact_of_zero (p : Int) (hp : 2≤p) (cols : List (Bool × Bool))
    (guard : total p (false,false) cols = 0) : ∀ s, s ∈ cols → s.1=s.2 := by
  have h := bound p hp (false,false) cols
  have hm : mismatch (false,false)=0 := rfl
  have proof : changes cols=0 := by have nn := nonneg cols; omega
  clear guard h hm
  induction cols with
  | nil => simp
  | cons s rest ih =>
    have tail := nonneg rest
    change mismatch s+changes rest=0 at proof
    have m : 0≤mismatch s := by
      unfold mismatch dist
      split <;> decide
    have mz : mismatch s=0 := by omega
    have sz : s.1=s.2 := by
      unfold mismatch dist at mz
      split at mz <;> rename_i e
      · exact e
      · contradiction
    intro v hv
    rcases List.mem_cons.mp hv with eq|mem
    · subst v; exact sz
    · exact ih (by omega) v mem

end Erdos41.CarryWordGuard
