module
prelude
public import RamseyPivotProfiles
public import RamseyPivotRankScale

@[expose] public section

namespace Erdos77MatrixPivots

open Erdos77Universality

/-- A column decoder reconstructs each matrix entry from a fixed list of
selected entries in that row. Linear column-span certificates supply such
decoders over every field. -/
def ColumnDecoder {V A : Type} (M : V → V → A) (S pins : List V) : Prop :=
  ∃ read : V → List A → A, ∀ x∈S, ∀ y∈S, M x y=read y (pins.map (M x))

/-- A decoder on d columns and an exact off-diagonal two-symbol fit force
at most d+k*2^d vertices, including all possible arbitrary diagonal values. -/
theorem subset_capacity {V A : Type} (M : V → V → A) (R : V → V → Bool)
    (sym : ∀ x y,R x y=R y x) (encode : Bool → A)
    (inj : ∀ x y,encode x=encode y → x=y) (S pins : List V) (k : Nat)
    (uniq : S.Nodup) (inside : pins⊆S) (cap : ∀ c T, Mono R c S T → T.length≤k)
    (fit : ∀ x∈S,∀ y∈S,x≠y → M x y=encode (R x y)) (decode : ColumnDecoder M S pins) :
    S.length ≤ pins.length+k*2^pins.length := by
  obtain ⟨read,recov⟩ := decode
  apply determining_pivots_bound sym S pins k uniq cap
  intro x hx xp y hy yp cols z hz zx zy
  have same : pins.map (M x)=pins.map (M y) := by
    apply List.map_congr_left
    intro p pp
    have xn : x≠p := fun e => xp (e ▸ pp)
    have yn : y≠p := fun e => yp (e ▸ pp)
    rw [fit x hx p (inside pp) xn,fit y hy p (inside pp) yn,cols p pp]
  apply inj
  rw [←fit x hx z hz (Ne.symm zx),←fit y hy z hz (Ne.symm zy)]
  rw [recov x hx z hz,recov y hy z hz,same]

/-- The scalar linear combination has a fixed coefficient vector per
output column, so it is a genuine row-independent decoding function. -/
theorem decoder_of_linear_factor {V A : Type} [Add A] [Mul A] [Zero A] (M : V → V → A)
    (S pins : List V) (weights : V → List A)
    (eq : ∀ x∈S, ∀ y∈S, M x y =
      (List.zipWith (fun a b => a*b) (pins.map (M x)) (weights y)).foldl (·+·) 0) :
    ColumnDecoder M S pins := ⟨fun y row => (List.zipWith (fun a b => a*b) row (weights y)).foldl (·+·) 0,eq⟩

end Erdos77MatrixPivots

#print axioms Erdos77MatrixPivots.subset_capacity
#print axioms Erdos77MatrixPivots.decoder_of_linear_factor
