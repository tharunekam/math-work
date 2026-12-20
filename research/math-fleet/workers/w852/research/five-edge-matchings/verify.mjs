// Independent exhaustive checks of the three-color premise and the normalized four-color theorem.
function assert(test, why) {
  if (!test) throw Error(why);
}
function disjoint(a, b) {
  return a[0] !== b[0] && a[1] !== b[1];
}
function triples(n) {
  const out = [];
  for (let i = 0; i < n; i++) for (let j = i + 1; j < n; j++)
    for (let k = j + 1; k < n; k++) out.push([i, j, k]);
  return out;
}
const reorder = [[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]];
const cellNumber = ([i, j]) => 9*i+j;
const signature = edges => edges.map(cellNumber).sort((a,b)=>a-b).join(",");
const base = [[0,0],[1,1],[2,2]];
const choices = triples(9);
let secondMatchings = 0, eligibleCells = 0;
const exceptional = new Set();
for (const rows of choices) for (const cols of choices) for (const perm of reorder) {
  const second = rows.map((r, i) => [r, cols[perm[i]]]);
  const pairs = [];
  for (const a of base) for (const b of second) if (disjoint(a,b)) pairs.push([a,b]);
  const bad = [];
  for (let r=0; r<9; r++) for (let c=0; c<9; c++) {
    const e=[r,c];
    if (!pairs.some(([a,b])=>disjoint(a,e)&&disjoint(b,e))) bad.push(e);
  }
  eligibleCells += bad.length;
  secondMatchings++;
  for (let i=0; i<bad.length; i++) for (let j=i+1;j<bad.length;j++) {
    if (!disjoint(bad[i],bad[j])) continue;
    for (let k=j+1;k<bad.length;k++) {
      if (disjoint(bad[i],bad[k])&&disjoint(bad[j],bad[k]))
        exceptional.add(signature(second)+"/"+signature([bad[i],bad[j],bad[k]]));
    }
  }
}
const expected = new Set();
for (const cycle of [[[0,1],[1,2],[2,0]], [[0,2],[1,0],[2,1]]]) {
  const p=signature(base), q=signature(cycle);
  expected.add(p+"/"+q); expected.add(q+"/"+p); expected.add(q+"/"+q);
}
assert(exceptional.size===expected.size && [...expected].every(x=>exceptional.has(x)),
  "The three-color obstruction list differs from the two derangements and their placements.");
assert(secondMatchings===42336 && eligibleCells===12561, "Three-color coverage failed.");

// Row and column partitions are independent, with label 7 representing a vertex outside all supports.
const partitions = [[4,4,4],[4,4,5],[4,5,4],[4,5,5],[4,5,6]];
function lifted(row, col, color) {
  const core = [1,2,3].map(i=>[i,color===2 ? 1+i%3 : i]);
  return [...core, [0,col[color]], [row[color],0]];
}
function hasExtension(e, colors) {
  const [a,b,c]=colors.map(m=>m.filter(f=>disjoint(e,f)));
  for (const x of a) for (const y of b) {
    if (disjoint(x,y) && c.some(z=>disjoint(x,z)&&disjoint(y,z))) return true;
  }
  return false;
}
// Separate enumerator. Enumerate rainbow triples first, then mark every cell they can extend.
function extendibleCells(colors) {
  const flags=Array(64).fill(false);
  for (const a of colors[0]) for (const b of colors[1]) for (const c of colors[2]) {
    if (!disjoint(a,b)||!disjoint(b,c)||!disjoint(a,c)) continue;
    const rows = new Set([a[0],b[0],c[0]]), cols = new Set([a[1],b[1],c[1]]);
    for (let r=0;r<8;r++) if (!rows.has(r)) for (let s=0;s<8;s++) if(!cols.has(s)) flags[8*r+s]=true;
  }
  return flags;
}
const buckets={one:0,two:0};
let cells=0, triplesOfCandidates=0;
for (let p=0;p<5;p++) for (let q=0;q<5;q++) {
  const colors=[0,1,2].map(i=>lifted(partitions[p],partitions[q],i));
  const marks=extendibleCells(colors), blocked=[];
  for (let r=0;r<8;r++) for (let s=0;s<8;s++) {
    const e=[r,s], ok=hasExtension(e,colors);
    const bad=(r===0&&s===0)||(p===0&&q===0&&r===4&&s===4);
    assert(ok===marks[8*r+s] && ok===!bad, "Five-edge classification failed.");
    if (!ok) blocked.push(e);
    cells++;
  }
  buckets[blocked.length===1?"one":"two"]++;
  for (const [i,j,k] of triples(64)) {
    assert(marks[i]||marks[j]||marks[k],"Three distinct candidate edges all failed.");
    triplesOfCandidates++;
  }
}
// All common-support 5 by 5 triples, after normalizing their first matching to the identity.
function permutations(xs) {
  if (xs.length===0) return [[]];
  const out=[];
  for (let i=0;i<xs.length;i++)
    for (const tail of permutations(xs.slice(0,i).concat(xs.slice(i+1)))) out.push([xs[i],...tail]);
  return out;
}
const perfect=permutations([0,1,2,3,4]).map(p=>p.map((c,r)=>[r,c]));
let perfectTriples=0,perfectDouble=0;
for(const second of perfect) for(const third of perfect) {
  const colors=[perfect[0],second,third], flags=extendibleCells(colors);
  const blocked=[];
  for(let r=0;r<5;r++) for(let c=0;c<5;c++) if(!flags[8*r+c]) blocked.push([r,c]);
  assert(blocked.length===0 || (blocked.length===2 && disjoint(...blocked)),
    "Common-support perfect matchings have an unclassified obstruction.");
  if(blocked.length) {
    assert(new Set(colors.map(signature)).size===2,"Three distinct perfect matchings failed.");
    perfectDouble++;
  }
  perfectTriples++;
}
assert(perfectTriples===14400 && perfectDouble===60, "Common-board census failed.");
console.log(JSON.stringify({perfectTriples,perfectDouble,secondMatchings,eligibleCells,threeColorExceptions:exceptional.size,
  normalizedBoards:25,classifiedCells:cells,oneBadCell:buckets.one,twoBadCells:buckets.two,
  candidateTriples:triplesOfCandidates}));
