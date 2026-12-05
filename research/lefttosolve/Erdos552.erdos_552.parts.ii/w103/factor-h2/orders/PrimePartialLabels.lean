import PrimeFiber

/-! Enumerate any prescribed number of residues in a reflection-invariant subset. -/
namespace Ramsey552.PrimePartialLabels

def reflect {p : Nat} (a : Fin p) : Fin p := ⟨p-1-a.val,by have := a.isLt;omega⟩

theorem reflect_twice {p : Nat} (a : Fin p) : reflect (reflect a)=a := by
  apply Fin.ext;have := a.isLt;dsimp only [reflect];omega

/-- Pair extreme labels from the two ends. For odd size, include the fixed middle label. -/
def embed {h p : Nat} (room : h≤p) (x : Fin h) : Fin p :=
  ⟨if 2*x.val+1<h then x.val else if h<2*x.val+1 then p-h+x.val else p/2,by
    have := x.isLt
    split <;> first | omega | split <;> omega⟩

theorem injective {h p : Nat} (room : h≤p) (x y : Fin h)
    (eq : embed room x=embed room y) : x=y := by
  have hx := x.isLt;have hy := y.isLt
  have values := congrArg Fin.val eq
  dsimp only [embed] at values
  apply Fin.ext
  split at values <;> split at values <;> repeat first | split at values | omega

theorem commutes {h p : Nat} (room : h≤p) (odd : p%2=1) (x : Fin h) :
    embed room (reflect x)=reflect (embed room x) := by
  have := x.isLt
  apply Fin.ext
  dsimp only [embed,reflect]
  by_cases a : 2*x.val+1<h <;> by_cases b : h<2*x.val+1 <;>
    by_cases c : 2*(h-1-x.val)+1<h <;> by_cases d : h<2*(h-1-x.val)+1 <;>
    simp [a,b,c,d] <;> omega

theorem sum_reflect {h p : Nat} (room : h≤p) (odd : p%2=1) (x : Fin h) :
    (embed room x).val+(embed room (reflect x)).val+1=p := by
  rw [commutes room odd]
  have := (embed room x).isLt
  dsimp only [reflect]
  omega

#print axioms injective
#print axioms commutes
end Ramsey552.PrimePartialLabels
