private def pathAction (act : Action) (path : Nat) (forced left right : Nat → Bool) : Bool :=
  match act with
  | .unknown => false
  | .conflict _ _ => true
  | .forced _ _ p => forced p
  | .splitAt p => if path % 2 = 0 then left p else right p

private def checkPath : Nat → Nat → Nat → State → Nat → Bool
  | 0, _, _, _, _ => false
  | n+1, depth, path, s, i =>
    match depth with
    | 0 => check (n+1) s i
    | d+1 =>
      pathAction (nextAction s i) path
        (fun p => checkPath n (d+1) path (choose s p) i)
        (fun p => checkPath n d (path/2) (choose s p) (2*i+1))
        (fun p => checkPath n d (path/2) (erase s p) (2*i+2))
