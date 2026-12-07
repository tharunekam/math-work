export function guardCandidate(source) {
  const before='    let choices := withoutBits (rows v) used\n    if depth = 0 then withoutBits targets choices else\n      scanRow (fun w pending => pruneRows rows depth w (used ||| 2^w) pending) 22 choices targets';
  const after='    if withoutBits targets used = 0 then targets else\n      let choices := withoutBits (rows v) used\n      if depth = 0 then withoutBits targets choices else\n        scanRow (fun w pending => pruneRows rows depth w (used ||| 2^w) pending) 22 choices targets';
  const proofStart='  | succ depth ih =>\n    let choices := withoutBits (rows start) used\n    have available';
  const proofResult='  | succ depth ih =>\n    have live : withoutBits targets used ≠ 0 := by\n      intro empty\n      have gone : targets.testBit last = false := by\n        simpa only [pruneRows, if_pos empty] using removed\n      exact Bool.noConfusion (present.symm.trans gone)\n    rw [pruneRows, if_neg live] at removed\n    let choices := withoutBits (rows start) used\n    have available';
  const oldNonterminal='simpa only [pruneRows, if_neg terminal, step, choices] using removed';
  const newNonterminal='simpa only [if_neg terminal, step, choices] using removed';
  const start=source.indexOf('def pruneRows '), end=source.indexOf('\nstructure GuidedState where',start);
  if(start<0 || end<=start)throw Error('path helper is absent');
  let core=source.slice(start,end);
  for(const [old,next] of [[before,after],[proofStart,proofResult],[oldNonterminal,newNonterminal]]) {
    if(core.split(old).length!==2)throw Error('source context must be unique');
    core=core.replace(old,next);
  }
  return source.slice(0,start)+core+source.slice(end);
}
