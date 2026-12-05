"use strict";

// Exact six-colour certificate. Run with Node.js; no dependencies.
const assert = (x, why) => { if (!x) throw new Error(why); };
const mask = 74774032265350n;
const n = 6;
function multisets(len, low=0) {
  if (!len) return [[]];
  return Array.from({length:n-low}, (_, j) => low+j)
    .flatMap(i => multisets(len-1, i).map(t => [i,...t]));
}
const word = t => t.slice().sort((a,b) => a-b).join("");
const words = multisets(3).filter(t=>t[0]!==t[2]).map(word);
const quads = multisets(4);
const E = new Set(words.filter((_,i) => (mask & (1n<<BigInt(i)))!==0n));
const triples = q => q.map((_,i) => word(q.filter((_,j)=>j!==i)));
const firstTetrahedron = edges => quads.find(q=>triples(q).every(t=>edges.has(t)));
assert(E.size===18,"edge count");
assert(!firstTetrahedron(E),"template contains a tetrahedron");
const edge = (a,b,c)=>Number(E.has(word([a,b,c])));
const blocked = [], compatible = [];
for(let a=0;a<n;a++) for(let b=a+1;b<n;b++){
  const image = new Set([...E].map(t=>word([...t].map(i=>+i===b?a:+i))));
  const witness=firstTetrahedron(image);
  assert(witness,`free quotient by ${a},${b}`);
  blocked.push([a,b,witness]);
  const cols=Array.from({length:n},(_,k)=>k===a?-edge(a,a,b):
    k===b?-edge(a,b,b):edge(a,a,k)+edge(b,b,k)-2*edge(a,b,k));
  if(cols.every(v=>v>=0)) compatible.push([a,b,cols]);
}
const c01=compatible.find(([a,b])=>a===0&&b===1);
assert(c01 && JSON.stringify(c01[2])===JSON.stringify([0,0,1,0,0,1]),"strict compression");
function cyclic(a,b,c) {
  const count=new Set([a,b,c]).size;
  if(count!==2) return count===3;
  const doubled=a===b || a===c ? a : b, single=a===b ? c : (a===c ? b : a);
  return (doubled+1)%3===single;
}
const left=[0,null,1,1,0,0],right=[null,0,2,1,2,1];
for(const map of [left,right]) for(const t of E){
  const projected=[...t].map(i=>map[Number(i)]);
  if(projected.includes(null))continue;
  assert(cyclic(...projected),`invalid boundary projection ${t}`);
}
const balanced=[1,2,5]; let weight=0;
for(const a of balanced) for(const b of balanced) for(const c of balanced) weight+=edge(a,b,c);
assert(weight===15,"balanced mass must be 15/27");
const endpoints=[0,1].map(drop=>{
  const labels=Array.from({length:n},(_,i)=>i).filter(i=>i!==drop);
  const list=multisets(3).filter(t=>t[2]<5 && t[0]!==t[2]);
  return list.reduce((m,t,i)=>m+(BigInt(edge(...t.map(j=>labels[j])))<<BigInt(i)),0n).toString();
});
console.log(JSON.stringify({mask:mask.toString(),allowed:[...E],tetrahedra:0,left_projection:left,right_projection:right,
  blocked_quotients:blocked,compatible,balanced,balanced_accepted:weight,balanced_total:27,
  faces_deleting_zero_then_one:endpoints},null,2));
