import {readFileSync} from 'node:fs';

// Edge cuts are enumerated as vertex bipartitions, independently of bridges or DFS.
const index = x => 31-Math.clz32(x & -x);
function count(x) {
  let result = 0;
  for (; x; x &= x-1) result++;
  return result;
}
function* vertices(mask) {
  for (; mask; mask &= mask-1) yield index(mask);
}
function admissible(rows, side) {
  if (count(side)<3) return false;
  let exceptional = 0;
  for (const v of vertices(side)) {
    const degree = count(rows[v]&side);
    if (degree<2 || (degree===2 && ++exceptional>2)) return false;
  }
  return true;
}
function connected(rows, side) {
  let next=side & -side, seen=next;
  while (next) {
    let adjacent=0;
    for (const v of vertices(next)) adjacent |= rows[v];
    next=adjacent & side & ~seen;
    seen |= next;
  }
  return seen===side;
}
function check(rows, stats) {
  const n=rows.length, all=(1<<n)-1;
  if (!admissible(rows, all)) return;
  stats.admissible++;
  for (let v=0; v<n; v++) if (!connected(rows, all & ~(1<<v))) return;
  stats.twoConnected++;
  let low=0, high=0;
  for (let v=0; v<n; v++) {
    const degree=count(rows[v]);
    if (degree===2) low |= 1<<v;
    if (degree>=4) high |= 1<<v;
  }
  // Fix vertex 0 on the first side to count each unordered cut just once.
  for (let left=1; left<all; left+=2) {
    const right=all ^ left;
    if (count(left)<2 || count(right)<2) continue;
    let leftPorts=0, rightPorts=0, crossing=0;
    for (const v of vertices(left)) {
      const opposite=rows[v] & right;
      if (opposite) {
        leftPorts |= 1<<v;
        rightPorts |= opposite;
        crossing += count(opposite);
      }
      if (crossing>2) break;
    }
    if (crossing!==2) continue;
    stats.nontrivialCuts++;
    if (count(leftPorts)!==2 || count(rightPorts)!==2) throw Error('repeated attachment');
    let direct=false, pruned=false;
    for (const [side, ports] of [[left,leftPorts], [right,rightPorts]]) {
      const marked=side & low;
      if (!marked || (count(marked)===1 && !(ports & marked) && (ports & high))) {
        if (!admissible(rows,side)) throw Error('invalid whole side');
        direct=true;
      } else if (count(marked)===1 && (marked & ports)) {
        if (!admissible(rows,side & ~marked)) throw Error('invalid low-port deletion');
        pruned=true;
      }
    }
    if (direct) stats.retainedBySide++;
    else if (pruned) stats.prunedLowPort++;
    else {
      if (count(left&low)!==1 || count(right&low)!==1 || ((leftPorts|rightPorts)&(low|high))) {
        throw Error('unclassified cut');
      }
      stats.residualCuts++;
    }
  }
}
export function auditOrder(n) {
  const edges=[];
  for (let b=1; b<n; b++) for (let a=0; a<b; a++) edges.push([a,b]);
  const maximum=2 ** edges.length, rows=Array(n).fill(0);
  const stats={tested:maximum, admissible:0, twoConnected:0, nontrivialCuts:0,
    retainedBySide:0, prunedLowPort:0, residualCuts:0};
  let previous=0;
  for (let code=0; code<maximum; code++) {
    const gray=code^(code>>>1);
    if (code) {
      const [a,b]=edges[index(gray^previous)];
      rows[a] ^= 1<<b;
      rows[b] ^= 1<<a;
    }
    previous=gray;
    check(rows,stats);
  }
  return stats;
}
const expected=JSON.parse(readFileSync(new URL('./small-graphs.json',import.meta.url),'utf8'));
for (let n=3; n<=7; n++) {
  const actual=auditOrder(n);
  if (JSON.stringify(actual)!==JSON.stringify(expected.edge_cut_by_order[n])) {
    throw Error('order '+n+' changed');
  }
  console.log(n, JSON.stringify(actual));
}
