import Mathlib

namespace Erdos132.FiveSpokeEncoding

abbrev Row := Fin 5 → Fin 7

def encode (row : Row) : Fin 16807 :=
  ⟨2401*(row 0).val + 343*(row 1).val + 49*(row 2).val + 7*(row 3).val + (row 4).val, by
    have h0 := (row 0).isLt
    have h1 := (row 1).isLt
    have h2 := (row 2).isLt
    have h3 := (row 3).isLt
    have h4 := (row 4).isLt
    omega⟩

def digit (n : Nat) : Fin 7 := ⟨n % 7, Nat.mod_lt _ (by decide)⟩

def decode (code : Fin 16807) : Row :=
  ![digit (code.val / 2401), digit (code.val / 343),
    digit (code.val / 49), digit (code.val / 7), digit code.val]

theorem decode_encode (row : Row) : decode (encode row) = row := by
  have h0 := (row 0).isLt
  have h1 := (row 1).isLt
  have h2 := (row 2).isLt
  have h3 := (row 3).isLt
  have h4 := (row 4).isLt
  funext position
  apply Fin.ext
  fin_cases position <;> dsimp [decode, encode, digit] <;> omega

def profile (first : Fin 7) (rest : Fin 16807) : Fin 6 → Fin 7 :=
  Fin.cases first (decode rest)

theorem profile_components (first : Fin 7) (rest : Fin 16807) :
    profile first rest =
      ![first, decode rest 0, decode rest 1, decode rest 2, decode rest 3, decode rest 4] := by
  funext i
  fin_cases i <;> rfl

theorem rebuild (actual : Fin 6 → Fin 7) :
    profile (actual 0) (encode (fun i : Fin 5 => actual i.succ)) = actual := by
  funext i
  exact Fin.cases rfl
    (fun j => congrFun (decode_encode (fun i : Fin 5 => actual i.succ)) j) i

end Erdos132.FiveSpokeEncoding

#print axioms Erdos132.FiveSpokeEncoding.decode_encode
#print axioms Erdos132.FiveSpokeEncoding.profile_components
#print axioms Erdos132.FiveSpokeEncoding.rebuild
