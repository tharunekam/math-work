prelude
import Init.Data.List.Lemmas
import Init.Data.Bool
namespace W99.SharedSmoke
structure Board where a : Nat
structure Claim where b : Nat
structure Pair where a : Nat
structure Key where
 N : Nat
 t : Nat
 O : List Nat
structure RowData where valid : Bool
opaque BoardSound : Board → Prop
opaque Dead : Nat → Nat → List Nat → Prop
opaque boardOK : (Nat → RowData) → Board → Bool
axiom audit {pool : Nat → RowData} : (∀ w, (pool w).valid=true) → ∀ b,boardOK pool b=true → BoardSound b
opaque accepts : Board → Claim → List Pair → (Nat → Nat → List Nat → Bool) → Nat → Nat → List Nat → Bool
axiom accepts_sound {b : Board} (h : BoardSound b) (c : Claim) (ds : List Pair)
    (out : Nat → Nat → List Nat → Bool) (children : ∀ n t os, out n t os=true → Dead n t os)
    {n t : Nat} {os : List Nat} : accepts b c ds out n t os=true → Dead n t os
inductive Routes where
  | nil
  | node (floor index : Nat) (claim : Claim) (discounts : List Pair) (children siblings : Routes)


def pick : Nat → List Board → Option Board
  | _, [] => none
  | 0, b::_ => some b
  | n+1, _::bs => pick n bs

theorem pick_mem : ∀ n bs b, pick n bs = some b → b ∈ bs
  | n, [], _, h => by cases n <;> simp [pick] at h
  | 0, a::as, b, h => by cases h; exact List.mem_cons_self
  | n+1, a::as, b, h => List.mem_cons_of_mem _ (pick_mem n as b h)

def follow (boards : List Board) (out : Nat → Nat → List Nat → Bool) :
    Routes → Nat → Nat → List Nat → Bool
  | .nil,_,_,_ => false
  | .node f j c ds kids rest,N,t,O =>
    if f=N then match pick j boards with
      | none => false
      | some b => accepts b c ds (fun n u os => follow boards out kids n u os || out n u os) N t O
    else follow boards out rest N t O

theorem follow_sound (boards : List Board) (good : ∀ b∈boards, BoardSound b)
    (out : Nat → Nat → List Nat → Bool) (closed : ∀ n t os, out n t os=true → Dead n t os) :
    ∀ ns n t os, follow boards out ns n t os=true → Dead n t os
  | .nil, _, _, _, h => by simp [follow] at h
  | .node f j c ds kids rest, n,t,os,h => by
    simp only [follow] at h
    split at h
    · cases g : pick j boards with
      | none => simp [g] at h
      | some b =>
        simp only [g] at h
        apply accepts_sound (good b (pick_mem j boards b g)) c ds _ _ h
        intro k u O yes
        simp only [Bool.or_eq_true] at yes
        rcases yes with inside | outside
        · exact follow_sound boards good out closed kids k u O inside
        · exact closed k u O outside
    · exact follow_sound boards good out closed rest n t os h

structure Parts where
  key : Key
  boards : List Board
  routes : Routes


def Checked (pool : Nat → RowData) (cut : Nat → Nat → List Nat → Bool) (p : Parts) : Prop :=
  p.boards.all (boardOK pool)=true ∧ follow p.boards cut p.routes p.key.N p.key.t p.key.O=true

theorem close {pool : Nat → RowData} (valid : ∀ w,(pool w).valid=true)
    {cut : Nat → Nat → List Nat → Bool} (closed : ∀ n t os,cut n t os=true → Dead n t os)
    (p : Parts) (h : Checked pool cut p) : Dead p.key.N p.key.t p.key.O :=
  follow_sound p.boards (fun b hb => audit valid b (List.all_eq_true.mp h.1 b hb))
    cut closed p.routes p.key.N p.key.t p.key.O h.2

#print axioms close
end W99.SharedSmoke
