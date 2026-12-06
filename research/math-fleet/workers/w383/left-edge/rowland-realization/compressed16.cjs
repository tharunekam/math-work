"use strict";
const assert=require("node:assert/strict");
const fs=require("node:fs");
const path=require("node:path");
const mask=65535;

function canonical(word) {
  let best=word;
  for (let i=1;i<16;++i) {
    word=(word>>>1)|((word&1)<<15);
    best=Math.min(best,word);
  }
  return best;
}

// The output at time 0 starts white. A black previous-column input coalesces
// the two choices after its first occurrence. Correct only the earlier bits
// when the wraparound specifies a black initial cell.
function successor(a,b) {
  let word=0,bit=0;
  for(let t=0;t<16;++t) {
    word|=bit<<t;
    bit=((a>>>t)&1)^(((b>>>t)&1)|bit);
  }
  if (bit && b) word^=2*(b&-b)-1;
  return word;
}

function nextWhite(a,b) {
  let distance=0;
  while (b!==0) {
    const c=successor(a,b);
    a=b; b=c; ++distance;
    if(distance>2000000) throw Error("unresolved deterministic segment");
  }
  return [canonical(a),distance];
}

const [first,distance]=nextWhite(0,mask);
const nodes=[first], seen=new Set(nodes), edges=new Map();
for(let i=0;i<nodes.length;++i) {
  const a=nodes[i], edgesHere=[];
  let odd=0;
  for(let v=a;v;v&=v-1) odd^=1;
  if(!odd) {
    const w=successor(a,0);
    const continuations=new Set([canonical(w),canonical(w^mask)]);
    for(const u of continuations) {
      const [n,d]=nextWhite(0,u);
      edgesHere.push([n,d+1]);
      if(!seen.has(n)) {nodes.push(n);seen.add(n);}
    }
  }
  edges.set(a,edgesHere);
}

const leaves=[];
function walk(node,col,ancestors) {
  assert(!ancestors.has(node),"reachable cycle");
  const next=new Set(ancestors);next.add(node);
  if(!edges.get(node).length) leaves.push(col+1);
  for(const [v,d] of edges.get(node)) walk(v,col+d,next);
}
walk(first,1+distance,new Set());
const expected=JSON.parse(fs.readFileSync(path.join(__dirname,"tree16.json"),"utf8"));
assert.equal(nodes.length,35);
assert.deepEqual(leaves.sort((a,b)=>a-b),expected.leaves.map(x=>x.first32).sort((a,b)=>a-b));
console.log(JSON.stringify({whiteStates:nodes.length,first32:leaves}));
