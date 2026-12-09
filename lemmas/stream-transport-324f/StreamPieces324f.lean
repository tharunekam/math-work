import StreamAsciiParts324f

namespace StreamPieces324f
open StreamAsciiSplit324f

abbrev ascii (c : Char) : Bool := c.utf8Size == 1
abbrev clean (c : Char) : Bool := c != '~'

structure Piece (p : List Char) (s : String) : Prop where
  ascii_ok : p.all ascii = true
  clean_ok : p.all clean = true
  value : String.ofList p = s

inductive Pieces : List (List Char) → List String → Prop where
  | nil : Pieces [] []
  | cons {r s rs ss} : Piece r s → Pieces rs ss → Pieces (r::rs) (s::ss)

theorem Pieces.facts {ps ss} (ok : Pieces ps ss) :
    ps.all (fun r => r.all ascii) = true ∧ ps.all (fun r => r.all clean) = true ∧
      ps.map String.ofList = ss := by
  induction ok with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons piece _ ih =>
    obtain ⟨ha,hc,hs⟩ := ih
    simp only [List.all_cons, List.map_cons, piece.ascii_ok,piece.clean_ok,ha,hc,hs,piece.value,
      Bool.and_self, and_self]

theorem glue_ascii (p : List Char) (ps : List (List Char))
    (ha : (p::ps).all (fun r => r.all ascii) = true) : (glue p ps).all ascii = true := by
  induction ps generalizing p with
  | nil =>
    change (_ && _) = true at ha
    rw [Bool.and_eq_true] at ha
    exact ha.1
  | cons q ps ih =>
    change (_ && _) = true at ha
    rw [Bool.and_eq_true] at ha
    have hp : p.all ascii = true := ha.1
    rw [glue,List.all_append,List.all_cons,hp,ih q ha.2]
    rfl

theorem archived (s : String) (p : List Char) (ps : List (List Char)) (out : List String)
    (hs : s = String.ofList (glue p ps)) (ok : Pieces (p::ps) out) :
    s.splitOn "~" = out := by
  obtain ⟨ha,hc,hv⟩ := ok.facts
  exact parts s p ps out hs (glue_ascii p ps ha) hc hv

#print axioms archived
end StreamPieces324f
