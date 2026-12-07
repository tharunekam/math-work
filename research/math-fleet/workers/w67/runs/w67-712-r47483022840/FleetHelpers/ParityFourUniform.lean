prelude
import Init.Core
import Init.Data.List.Notation

namespace FleetHelpers.ParityFourUniform

variable {I J : Type}

/-- Row and column subsequences retain the original order. -/
def rows : List (Sum I J) → List I
  | [] => []
  | Sum.inl i :: xs => i :: rows xs
  | Sum.inr _ :: xs => rows xs

def cols : List (Sum I J) → List J
  | [] => []
  | Sum.inl _ :: xs => cols xs
  | Sum.inr j :: xs => j :: cols xs

def parity (x y : Bool) : Bool := if x then !y else y

def parityEdge (M : I → J → Bool) (xs : List (Sum I J)) : Bool :=
  match rows xs, cols xs with
  | [_,_,_], [_] => true
  | [_], [_,_,_] => true
  | [i,j], [x,y] => parity (parity (M i x) (M i y)) (parity (M j x) (M j y))
  | _, _ => false

set_option maxHeartbeats 15000000

/-- For every sign matrix and any five vertices, a four-point deletion is missing. -/
theorem no_five (M : I → J → Bool) (a b c d e : Sum I J) :
    (parityEdge M [b,c,d,e] && parityEdge M [a,c,d,e] && parityEdge M [a,b,d,e] &&
     parityEdge M [a,b,c,e] && parityEdge M [a,b,c,d]) = false := by
  cases a with
  | inl ra =>
    cases b with
    | inl rb =>
      cases c with
      | inl rc =>
        cases d with
        | inl rd =>
          cases e with
          | inl re =>
            rfl
          | inr ce =>
            rfl
        | inr cd =>
          cases e with
          | inl re =>
            rfl
          | inr ce =>
            change ((parity (parity (M rb cd) (M rb ce)) (parity (M rc cd) (M rc ce))) && (parity (parity (M ra cd) (M ra ce)) (parity (M rc cd) (M rc ce))) && (parity (parity (M ra cd) (M ra ce)) (parity (M rb cd) (M rb ce))) && true && true) = false
            cases M ra cd <;> cases M ra ce <;> cases M rb cd <;> cases M rb ce <;> cases M rc cd <;> cases M rc ce <;> rfl
      | inr cc =>
        cases d with
        | inl rd =>
          cases e with
          | inl re =>
            rfl
          | inr ce =>
            change ((parity (parity (M rb cc) (M rb ce)) (parity (M rd cc) (M rd ce))) && (parity (parity (M ra cc) (M ra ce)) (parity (M rd cc) (M rd ce))) && true && (parity (parity (M ra cc) (M ra ce)) (parity (M rb cc) (M rb ce))) && true) = false
            cases M ra cc <;> cases M ra ce <;> cases M rb cc <;> cases M rb ce <;> cases M rd cc <;> cases M rd ce <;> rfl
        | inr cd =>
          cases e with
          | inl re =>
            change ((parity (parity (M rb cc) (M rb cd)) (parity (M re cc) (M re cd))) && (parity (parity (M ra cc) (M ra cd)) (parity (M re cc) (M re cd))) && true && true && (parity (parity (M ra cc) (M ra cd)) (parity (M rb cc) (M rb cd)))) = false
            cases M ra cc <;> cases M ra cd <;> cases M rb cc <;> cases M rb cd <;> cases M re cc <;> cases M re cd <;> rfl
          | inr ce =>
            change (true && true && (parity (parity (M ra cd) (M ra ce)) (parity (M rb cd) (M rb ce))) && (parity (parity (M ra cc) (M ra ce)) (parity (M rb cc) (M rb ce))) && (parity (parity (M ra cc) (M ra cd)) (parity (M rb cc) (M rb cd)))) = false
            cases M ra cc <;> cases M ra cd <;> cases M ra ce <;> cases M rb cc <;> cases M rb cd <;> cases M rb ce <;> rfl
    | inr cb =>
      cases c with
      | inl rc =>
        cases d with
        | inl rd =>
          cases e with
          | inl re =>
            rfl
          | inr ce =>
            change ((parity (parity (M rc cb) (M rc ce)) (parity (M rd cb) (M rd ce))) && true && (parity (parity (M ra cb) (M ra ce)) (parity (M rd cb) (M rd ce))) && (parity (parity (M ra cb) (M ra ce)) (parity (M rc cb) (M rc ce))) && true) = false
            cases M ra cb <;> cases M ra ce <;> cases M rc cb <;> cases M rc ce <;> cases M rd cb <;> cases M rd ce <;> rfl
        | inr cd =>
          cases e with
          | inl re =>
            change ((parity (parity (M rc cb) (M rc cd)) (parity (M re cb) (M re cd))) && true && (parity (parity (M ra cb) (M ra cd)) (parity (M re cb) (M re cd))) && true && (parity (parity (M ra cb) (M ra cd)) (parity (M rc cb) (M rc cd)))) = false
            cases M ra cb <;> cases M ra cd <;> cases M rc cb <;> cases M rc cd <;> cases M re cb <;> cases M re cd <;> rfl
          | inr ce =>
            change (true && (parity (parity (M ra cd) (M ra ce)) (parity (M rc cd) (M rc ce))) && true && (parity (parity (M ra cb) (M ra ce)) (parity (M rc cb) (M rc ce))) && (parity (parity (M ra cb) (M ra cd)) (parity (M rc cb) (M rc cd)))) = false
            cases M ra cb <;> cases M ra cd <;> cases M ra ce <;> cases M rc cb <;> cases M rc cd <;> cases M rc ce <;> rfl
      | inr cc =>
        cases d with
        | inl rd =>
          cases e with
          | inl re =>
            change ((parity (parity (M rd cb) (M rd cc)) (parity (M re cb) (M re cc))) && true && true && (parity (parity (M ra cb) (M ra cc)) (parity (M re cb) (M re cc))) && (parity (parity (M ra cb) (M ra cc)) (parity (M rd cb) (M rd cc)))) = false
            cases M ra cb <;> cases M ra cc <;> cases M rd cb <;> cases M rd cc <;> cases M re cb <;> cases M re cc <;> rfl
          | inr ce =>
            change (true && (parity (parity (M ra cc) (M ra ce)) (parity (M rd cc) (M rd ce))) && (parity (parity (M ra cb) (M ra ce)) (parity (M rd cb) (M rd ce))) && true && (parity (parity (M ra cb) (M ra cc)) (parity (M rd cb) (M rd cc)))) = false
            cases M ra cb <;> cases M ra cc <;> cases M ra ce <;> cases M rd cb <;> cases M rd cc <;> cases M rd ce <;> rfl
        | inr cd =>
          cases e with
          | inl re =>
            change (true && (parity (parity (M ra cc) (M ra cd)) (parity (M re cc) (M re cd))) && (parity (parity (M ra cb) (M ra cd)) (parity (M re cb) (M re cd))) && (parity (parity (M ra cb) (M ra cc)) (parity (M re cb) (M re cc))) && true) = false
            cases M ra cb <;> cases M ra cc <;> cases M ra cd <;> cases M re cb <;> cases M re cc <;> cases M re cd <;> rfl
          | inr ce =>
            rfl
  | inr ca =>
    cases b with
    | inl rb =>
      cases c with
      | inl rc =>
        cases d with
        | inl rd =>
          cases e with
          | inl re =>
            rfl
          | inr ce =>
            change (true && (parity (parity (M rc ca) (M rc ce)) (parity (M rd ca) (M rd ce))) && (parity (parity (M rb ca) (M rb ce)) (parity (M rd ca) (M rd ce))) && (parity (parity (M rb ca) (M rb ce)) (parity (M rc ca) (M rc ce))) && true) = false
            cases M rb ca <;> cases M rb ce <;> cases M rc ca <;> cases M rc ce <;> cases M rd ca <;> cases M rd ce <;> rfl
        | inr cd =>
          cases e with
          | inl re =>
            change (true && (parity (parity (M rc ca) (M rc cd)) (parity (M re ca) (M re cd))) && (parity (parity (M rb ca) (M rb cd)) (parity (M re ca) (M re cd))) && true && (parity (parity (M rb ca) (M rb cd)) (parity (M rc ca) (M rc cd)))) = false
            cases M rb ca <;> cases M rb cd <;> cases M rc ca <;> cases M rc cd <;> cases M re ca <;> cases M re cd <;> rfl
          | inr ce =>
            change ((parity (parity (M rb cd) (M rb ce)) (parity (M rc cd) (M rc ce))) && true && true && (parity (parity (M rb ca) (M rb ce)) (parity (M rc ca) (M rc ce))) && (parity (parity (M rb ca) (M rb cd)) (parity (M rc ca) (M rc cd)))) = false
            cases M rb ca <;> cases M rb cd <;> cases M rb ce <;> cases M rc ca <;> cases M rc cd <;> cases M rc ce <;> rfl
      | inr cc =>
        cases d with
        | inl rd =>
          cases e with
          | inl re =>
            change (true && (parity (parity (M rd ca) (M rd cc)) (parity (M re ca) (M re cc))) && true && (parity (parity (M rb ca) (M rb cc)) (parity (M re ca) (M re cc))) && (parity (parity (M rb ca) (M rb cc)) (parity (M rd ca) (M rd cc)))) = false
            cases M rb ca <;> cases M rb cc <;> cases M rd ca <;> cases M rd cc <;> cases M re ca <;> cases M re cc <;> rfl
          | inr ce =>
            change ((parity (parity (M rb cc) (M rb ce)) (parity (M rd cc) (M rd ce))) && true && (parity (parity (M rb ca) (M rb ce)) (parity (M rd ca) (M rd ce))) && true && (parity (parity (M rb ca) (M rb cc)) (parity (M rd ca) (M rd cc)))) = false
            cases M rb ca <;> cases M rb cc <;> cases M rb ce <;> cases M rd ca <;> cases M rd cc <;> cases M rd ce <;> rfl
        | inr cd =>
          cases e with
          | inl re =>
            change ((parity (parity (M rb cc) (M rb cd)) (parity (M re cc) (M re cd))) && true && (parity (parity (M rb ca) (M rb cd)) (parity (M re ca) (M re cd))) && (parity (parity (M rb ca) (M rb cc)) (parity (M re ca) (M re cc))) && true) = false
            cases M rb ca <;> cases M rb cc <;> cases M rb cd <;> cases M re ca <;> cases M re cc <;> cases M re cd <;> rfl
          | inr ce =>
            rfl
    | inr cb =>
      cases c with
      | inl rc =>
        cases d with
        | inl rd =>
          cases e with
          | inl re =>
            change (true && true && (parity (parity (M rd ca) (M rd cb)) (parity (M re ca) (M re cb))) && (parity (parity (M rc ca) (M rc cb)) (parity (M re ca) (M re cb))) && (parity (parity (M rc ca) (M rc cb)) (parity (M rd ca) (M rd cb)))) = false
            cases M rc ca <;> cases M rc cb <;> cases M rd ca <;> cases M rd cb <;> cases M re ca <;> cases M re cb <;> rfl
          | inr ce =>
            change ((parity (parity (M rc cb) (M rc ce)) (parity (M rd cb) (M rd ce))) && (parity (parity (M rc ca) (M rc ce)) (parity (M rd ca) (M rd ce))) && true && true && (parity (parity (M rc ca) (M rc cb)) (parity (M rd ca) (M rd cb)))) = false
            cases M rc ca <;> cases M rc cb <;> cases M rc ce <;> cases M rd ca <;> cases M rd cb <;> cases M rd ce <;> rfl
        | inr cd =>
          cases e with
          | inl re =>
            change ((parity (parity (M rc cb) (M rc cd)) (parity (M re cb) (M re cd))) && (parity (parity (M rc ca) (M rc cd)) (parity (M re ca) (M re cd))) && true && (parity (parity (M rc ca) (M rc cb)) (parity (M re ca) (M re cb))) && true) = false
            cases M rc ca <;> cases M rc cb <;> cases M rc cd <;> cases M re ca <;> cases M re cb <;> cases M re cd <;> rfl
          | inr ce =>
            rfl
      | inr cc =>
        cases d with
        | inl rd =>
          cases e with
          | inl re =>
            change ((parity (parity (M rd cb) (M rd cc)) (parity (M re cb) (M re cc))) && (parity (parity (M rd ca) (M rd cc)) (parity (M re ca) (M re cc))) && (parity (parity (M rd ca) (M rd cb)) (parity (M re ca) (M re cb))) && true && true) = false
            cases M rd ca <;> cases M rd cb <;> cases M rd cc <;> cases M re ca <;> cases M re cb <;> cases M re cc <;> rfl
          | inr ce =>
            rfl
        | inr cd =>
          cases e with
          | inl re =>
            rfl
          | inr ce =>
            rfl

end FleetHelpers.ParityFourUniform

#print axioms FleetHelpers.ParityFourUniform.no_five
