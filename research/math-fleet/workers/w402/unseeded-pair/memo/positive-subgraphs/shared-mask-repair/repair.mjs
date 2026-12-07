export function repairMask(source) {
  const bad='      have lost : (withoutBits targets choices).testBit last = false := by\n        simpa only [pruneRows, if_pos rfl, choices] using removed';
  if(source.split(bad).length!==2)throw Error('Expected one closed terminal branch');
  let text=source.replace(bad,'      have lost : (withoutBits targets choices).testBit last = false := removed');
  if(!text.includes('theorem pruneRowCycles_removed '))return text;
  const start=text.indexOf('theorem pruneRowCycles_removed '),proof=text.indexOf(' := by\n',start)+7;
  const end=text.indexOf('\nend W402.EndpointMasks',proof);
  if(proof<start||end<proof)throw Error('Expected a complete cycle-pruning theorem');
  const statement=text.slice(start,proof);
  const guard=statement.includes('(guide : Nat)'), layered=statement.includes('(codes : PhaseCodes)');
  const combinator=`private theorem threeCuts {P Q R : Prop} (long : Bool) (first second third : Nat → Nat)
    (targets last : Nat)
    (one : ∀ t, t.testBit last = true → (first t).testBit last = false → P)
    (two : ∀ t, t.testBit last = true → (second t).testBit last = false → Q)
    (three : ∀ t, t.testBit last = true → (third t).testBit last = false → R)
    (present : targets.testBit last = true)
    (removed : (if long then third (second (first targets)) else second (first targets)).testBit last = false) :
    P ∨ Q ∨ R := by
  cases a : (first targets).testBit last with
  | false => exact Or.inl (one _ present a)
  | true =>
    cases b : (second (first targets)).testBit last with
    | false => exact Or.inr (Or.inl (two _ a b))
    | true =>
      cases long with
      | false =>
        change (second (first targets)).testBit last = false at removed
        rw [b] at removed
        cases removed
      | true => exact Or.inr (Or.inr (three _ b removed))

set_option maxRecDepth 16384 in
`;
  const args=layered?`  exact threeCuts true
    (scanPhase rows (codes 0) 3 start) (scanPhase rows (codes 1) 7 start)
    (scanPhase rows (codes 2) 15 start) targets last
    (fun t yes no => scanPhase_removed rows neighbors edge (codes 0) 3 start t last yes no)
    (fun t yes no => scanPhase_removed rows neighbors edge (codes 1) 7 start t last yes no)
    (fun t yes no => scanPhase_removed rows neighbors edge (codes 2) 15 start t last yes no)
    present removed
`:`  let used := 2^start
  exact threeCuts long (pruneRows rows 3 start used) (pruneRows rows 7 start used)
    (${guard?'pruneFifteen guide rows':'pruneRows rows 15'} start used) targets last
    (fun t yes no => pruneRows_removed rows neighbors edge 3 start used t last yes no)
    (fun t yes no => pruneRows_removed rows neighbors edge 7 start used t last yes no)
    (fun t yes no => ${guard?'pruneFifteen_removed guide rows neighbors edge':'pruneRows_removed rows neighbors edge 15'} start used t last yes no)
    present removed
`;
  return text.slice(0,start)+combinator+statement+args+text.slice(end);
}
