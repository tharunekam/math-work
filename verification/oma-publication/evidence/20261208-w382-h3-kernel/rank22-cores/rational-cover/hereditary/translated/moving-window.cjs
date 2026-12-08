"use strict";

/** Enumerate exactly the progressions with a given largest right point. */
function makeMovingWindow(depth, direct, coreIndices) {
  const LAST = 2 ** 44;
  const progressions = Array.from({length: depth}, (_, j) => {
    const end = 45+j, table = [];
    for (let d = 1; 3*d <= end; d++) {
      let lo = 0, hi = 0, right = 0;
      for (let k = 1; k <= 3; k++) {
        const x = end-k*d;
        if (x < 32) lo |= 1<<x;
        else if (x < 45) hi |= 1<<(x-32);
        else right |= 1<<(x-45);
      }
      table.push([lo,hi,right]);
    }
    return table;
  });
  function bounded(word, limit) {
    if (limit >= 17 && limit <= 19 && coreIndices[limit].find(word)) return true;
    return direct(word, limit) >= 0;
  }
  function prove(word, goal, history) {
    const originalLow = word|0, originalHigh = Math.floor(word/2**32);
    function visit(view, length, selected, prefix) {
      const limit = goal-selected;
      if (bounded(view,limit)) {
        if (history) history.push([length,prefix,view,limit]);
        return true;
      }
      if (length === depth) return false;
      const next = Math.floor(view/2);
      // The branch in which the first remaining site is false costs no point.
      if (!visit(next,length+1,selected,prefix)) return false;
      const forbidden=progressions[length].some(([lo,hi,mask]) =>
        (originalLow&lo)===lo && (originalHigh&hi)===hi && (prefix&mask)===mask);
      // A progression among the known original left and selected prefix rules out the true branch.
      if (forbidden) return true;
      // Once true, this physical site enters the new virtual left half at bit 44.
      return visit(next+LAST,length+1,selected+1,prefix|(1<<length));
    }
    return visit(word,0,0,0);
  }
  return {prove};
}
module.exports={makeMovingWindow};
