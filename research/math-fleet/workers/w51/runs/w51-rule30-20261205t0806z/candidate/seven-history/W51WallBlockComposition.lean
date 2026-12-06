import W51WallFiveReset

/-! A general composition criterion for inverse-stage resets. A
block first sends every leading stack of fixed depth to one known
state. If that known stack can encode words beginning in the
block's own prefix, its spatial cost then repeats additively. -/
namespace W51.WallBlockComposition

open W51.WallCascade W51.WallFiveReset

def chain (block : List Bool) (known : List Pair) : Nat → List Bool
  | 0 => []
  | n+1 => block++encode known (chain block known n)

private theorem zero_encode (known : List Pair) : encode known []=[] := by
  induction known with
  | nil => rfl
  | cons s ss ih => rw [encode,ih] <;> rfl

private theorem zero_signal (known : List Pair) : signal known []=[] := by
  induction known with
  | nil => rfl
  | cons s ss ih => exact ih

theorem encoded_length (known : List Pair) (xs : List Bool) : (encode known xs).length=xs.length :=
  W51.WallFiveReset.encode_length known xs

theorem chain_length (block : List Bool) (known : List Pair) (n : Nat) :
    (chain block known n).length=block.length*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [chain,List.length_append,encoded_length,ih,Nat.mul_succ,Nat.add_comm]

theorem chain_closes (depth : Nat) (p q : List Bool) (known : List Pair)
    (ground : ∀ s : List Pair, s.length=depth → run (p++q) s=known)
    (aligned : ∀ xs : List Bool, signal known (encode known (p++xs))=p++xs)
    (n : Nat) (a b : List Pair) (ha : a.length=depth*n) (hb : b.length=depth*n) :
    run (chain (p++q) known n) a=run (chain (p++q) known n) b := by
  induction n generalizing a b with
  | zero => cases a <;> cases b <;> simp_all
  | succ n ih =>
    let block := p++q
    let w := chain block known n
    have sends : signal known (encode known w)=w := by
      cases n with
      | zero =>
        change signal known (encode known [])=[]
        rw [zero_encode,zero_signal]
      | succ i =>
        change signal known (encode known ((p++q)++encode known (chain block known i)))=_
        rw [List.append_assoc]
        exact aligned _
    have parts (s : List Pair) (len : s.length=depth*(n+1)) :
        (s.take depth).length=depth ∧ (s.drop depth).length=depth*n := by
      simp only [List.length_take,List.length_drop,len,Nat.mul_succ]
      omega
    have one (s : List Pair) (len : s.length=depth*(n+1)) :
        run (chain block known (n+1)) s=
          run (encode known w) known++run w (run (signal (s.take depth) block) (s.drop depth)) := by
      calc
        _ = run (chain block known (n+1)) (s.take depth++s.drop depth) :=
          congrArg _ (List.take_append_drop depth s).symm
        _ = _ := by
          rw [chain,append_run,split_layers,ground _ (parts s len).1,split_layers,sends]
    rw [one a ha,one b hb]
    apply congrArg (List.append _)
    apply ih
    · rw [run_length]; exact (parts a ha).2
    · rw [run_length]; exact (parts b hb).2

#print axioms chain_length
#print axioms chain_closes
end W51.WallBlockComposition
