import { pairedDiagonalGate } from "./paired_diagonal_gate.mjs";

// An area bound for the number of k = 1 (mod 3) tiles that can still start.
// This counts optional tiles. Unchosen labels contribute no character.
function upperCount(labels, area) {
  let sum = 0, cost = 0, count = 0;
  for (const k of labels) {
    const a = k*(k+1);
    sum += a;
    if (k%3 === 1 && cost+a <= area) {
      cost += a;
      count++;
    }
  }
  return sum<area ? -1 : count;
}

// On a small remaining pool, meet exact area separately on its two halves.
// For a repeated sum only the largest number of nonzero characters matters.
export function exactAdditionalCount(labels, area) {
  function halfCounts(items) {
    let possible = new Map([[0,0]]);
    for (const k of items) {
      const a = k*(k+1), add = Number(k%3===1);
      const next = new Map(possible);
      for (const [s,c] of possible) {
        if (s+a <= area) next.set(s+a, Math.max(next.get(s+a) ?? -1, c+add));
      }
      possible = next;
    }
    return possible;
  }
  const middle = Math.floor(labels.length/2);
  const left = halfCounts(labels.slice(0,middle));
  const right = halfCounts(labels.slice(middle));
  let best = -1;
  for (const [s,c] of left) if (right.has(area-s))
    best = Math.max(best, c+right.get(area-s));
  return best;
}

export function optionalPairedGate(width, height, labels, exactLimit = 12) {
  if (width!==height || !Number.isSafeInteger(width) || width<=0)
    throw Error("The diagonal character calculation requires a square");
  if (labels.some((x,i)=>!Number.isSafeInteger(x)||x<1||(i>0&&labels[i-1]<=x)))
    throw Error("Expected distinct, decreasing oblong labels");
  const gates = new Map();
  const memo = new Map();
  const big = labels.length>52;
  const bits = labels.map((_,i)=>big ? 1n<<BigInt(i) : 2**i);
  const member = big ? (m,b)=>!!(m & b) : (m,b)=>Math.floor(m/b)%2===1;
  const residue = width%3===0 ? 0 : 2;
  const statistics = {calls:0, exact:0, impossibleArea:0, impossiblePhase:0};
  function gate(remaining, span, area, schedule) {
    statistics.calls++;
    const available = [];
    for (let i=labels.length-1;i>=0;i--) {
      if (labels[i]>span) break;
      if (member(remaining,bits[i])) available.push(labels[i]);
    }
    let extra;
    if (available.length <= exactLimit) {
      statistics.exact++;
      const key = available.join(",")+":"+area;
      extra = memo.get(key);
      if (extra===undefined) {
        extra=exactAdditionalCount(available,area);
        if (memo.size>=8192) memo.clear();
        memo.set(key,extra);
      }
    } else {
      extra=upperCount(available,area);
    }
    if(extra<0) { statistics.impossibleArea++; return false; }
    let started=0;
    for(const [k] of schedule) if(k%3===1) started++;
    let maxTotal=started+extra;
    // Adding one entry to each diagonal of a feasible 3x3 contingency
    // table increases all row/column margins by one and never changes a
    // previously fixed tile. Feasible downward closures are nested in
    // this residue class. An upper bound is therefore enough here.
    maxTotal -= (maxTotal-residue+3)%3;
    if (maxTotal<started) { statistics.impossiblePhase++; return false; }
    if (!gates.has(maxTotal))
      gates.set(maxTotal,pairedDiagonalGate(width,Array(maxTotal).fill(1)));
    const ok = gates.get(maxTotal)(schedule);
    if (!ok) statistics.impossiblePhase++;
    return ok;
  }
  gate.statistics = statistics;
  return gate;
}
