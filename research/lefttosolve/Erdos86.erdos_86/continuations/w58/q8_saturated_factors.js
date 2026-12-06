'use strict';

// Exhaustive finite factor checks used in the Q8 saturation argument.
// A mask is a vertex subset of Q4; bit x is its membership indicator.
// This is not a search over Q8 graphs or a Lean checker receipt.

const assert = (ok, message) => { if (!ok) throw new Error(message); };
const n=4, V=16, dirs=[0,1,2,3], verts=Array.from({length:V},(_,v)=>v);
const bit=(m,x)=>(m>>>x)&1;
const neighbors=x=>dirs.map(i=>x^(1<<i));
const vertexList=m=>verts.filter(x=>bit(m,x));
const hex=m=>m.toString(16).padStart(4,'0');
const pop=m=>vertexList(m).length;

function isConnected(mask) {
  const list=vertexList(mask);
  if(!list.length)return false;
  const seen=new Set([list[0]]),todo=[list[0]];
  while(todo.length)for(const y of neighbors(todo.pop()))
    if(bit(mask,y)&&!seen.has(y)){seen.add(y);todo.push(y);}
  return seen.size===list.length;
}
function permutations(xs){
  return xs.length?xs.flatMap((x,k)=>permutations(xs.filter((_,j)=>j!==k)).map(p=>[x,...p])):[[]];
}
const perms=permutations(dirs);
function orbit(mask){
  const result=new Set();
  for(const p of perms)for(let translation=0;translation<V;translation++){
    let image=0;
    for(const x of vertexList(mask)){
      let y=translation;for(const i of dirs)if(bit(x,i))y^=1<<p[i];
      image|=1<<y;
    }
    result.add(image);
  }
  return result;
}
const squares=[];
for(const i of dirs)for(const j of dirs)if(i<j)
  for(const x of verts)if(!bit(x,i)&&!bit(x,j))squares.push([x,x^(1<<i),x^(1<<j),x^(1<<i)^(1<<j)]);
assert(squares.length===24,'Q4 geometric square count');
const perimeter=q=>[[q[0],q[1]],[q[0],q[2]],[q[1],q[3]],[q[2],q[3]]];
const key=(a,b)=>Math.min(a,b)*16+Math.max(a,b);
const classMasks=[];
let evenBoundaryTwoRegular=0;
for(let mask=1;mask<2**V;mask++){
  const deg=verts.map(v=>neighbors(v).reduce((s,x)=>s+bit(mask,x),0));
  if(!verts.every(x=>deg[x]%2===0&&(!bit(mask,x)||deg[x]===2)))continue;
  evenBoundaryTwoRegular++;
  if(isConnected(mask))classMasks.push(mask);
}
const noncanonical=0x0776, canonical=0xd18b;
const O=orbit(noncanonical),C=orbit(canonical);
assert([...O].every(x=>!C.has(x)),'distinct isometry classes');
assert(O.size+C.size===classMasks.length&&classMasks.every(x=>O.has(x)||C.has(x)),'exhaustive orbit union');
const opposite=(mask,q)=>bit(mask,q[0])===bit(mask,q[3])&&bit(mask,q[1])===bit(mask,q[2])&&bit(mask,q[0])!==bit(mask,q[1]);
const oppositeCounts=new Set([...O].map(m=>squares.filter(q=>opposite(m,q)).length));
assert(oppositeCounts.size===1&&[...oppositeCounts][0]>0,'opposite-pair face in every noncanonical case');
assert([...C].every(m=>squares.every(q=>!opposite(m,q))),'canonical class has no such obstruction');

const comp=canonical^0xffff, P=vertexList(canonical), Q=vertexList(comp);
assert(isConnected(comp)&&Q.every(x=>neighbors(x).filter(y=>bit(comp,y)).length===2),'canonical complement C8');
const boundary=verts.flatMap(x=>neighbors(x).filter(y=>x<y&&bit(canonical,x)!==bit(canonical,y)).map(y=>[x,y]));
const incident=verts.map(v=>boundary.filter(e=>e.includes(v)));
const facesByCount=Array.from({length:5},(_,k)=>squares.filter(q=>q.reduce((s,x)=>s+bit(canonical,x),0)===k));
const complementEdges=Q.flatMap(x=>neighbors(x).filter(y=>x<y&&bit(comp,y)).map(y=>[x,y]));
const equalPairs=[];
for(const q of facesByCount[1]){
  const inner=perimeter(q).filter(([x,y])=>bit(comp,x)&&bit(comp,y)).map(([a,b])=>key(a,b));
  assert(inner.length===2,'one-cycle-vertex face has two complement edges');
  equalPairs.push(inner);
}
const reached=new Set([key(...complementEdges[0])]);
for(let t=0;t<complementEdges.length;t++)for(const [a,b]of equalPairs){
  if(reached.has(a))reached.add(b);
  if(reached.has(b))reached.add(a);
}
assert(reached.size===complementEdges.length,'one-vertex faces connect all complement edge variables');
const matchingProfiles=[];
function enumerateMatching(used, chosen){
  if(used===0xffff){
    const ids=new Set(chosen);
    for(const q of facesByCount[1]){
      const r=perimeter(q).filter(([a,b])=>ids.has(key(a,b))).length;
      assert(r===1,'one selected rung at singleton cycle vertex');
    }
    const counts=facesByCount[2].map(q=>perimeter(q).filter(([a,b])=>ids.has(key(a,b))).length);
    assert(counts.some(r=>r>0),'some two-cycle-vertex face has a selected rung');
    const allowed=[0,1].filter(e=>counts.every(r=>[0,1,3].includes(r+e)));
    assert(allowed.length===1,'fiber complement state is uniquely fixed by boundary matching');
    matchingProfiles.push({boundaryEdgeKeys:[...ids].sort((a,b)=>a-b),twoVertexFaceRungs:counts,forcedComplementState:allowed[0]});
    return;
  }
  const x=verts.find(v=>!bit(used,v));
  for(const [a,b]of incident[x])if(!bit(used,a)&&!bit(used,b))enumerateMatching(used|(1<<a)|(1<<b),[...chosen,key(a,b)]);
}
enumerateMatching(0,[]);
assert(matchingProfiles.length===4,'all four boundary perfect matchings');

const holderRows=[];
for(let n=1;n<=5;n++){
 const all=Array.from({length:n},(_,x)=>x).flatMap(x=>Array.from({length:n-x-1},(_,j)=>[x,x+j+1]));
 let checked=0,equality=0,regularEquality=0;
 for(let m=1;m<2**all.length;m++){
  const es=all.filter((_,j)=>bit(m,j)),d=Array(n).fill(0);
  for(const [x,y]of es){d[x]++;d[y]++;}
  const p=d.filter(k=>k>0).length,s=d.reduce((x,y)=>x+y,0),
   t=es.reduce((a,[x,y])=>a+2*d[x]*d[y],0);
  assert(t*p*p>=s*s*s,'length-three walk / Holder inequality');
  if(t*p*p===s*s*s){equality++;if(new Set(d.filter(k=>k>0)).size===1)regularEquality++;}
  checked++;
 }
 holderRows.push({vertices:n,nonemptyGraphs:checked,equality,regularEquality});
}
const summary={scope:'Q4 even-boundary induced-cycle classification and canonical fiber constraints; generic small-graph Holder replay',
 nonemptyVertexMasks:65535,evenBoundaryTwoRegular,connectedCycles:classMasks.length,
 lengths:[...new Set(classMasks.map(pop))],orbitSizes:{noncanonical:O.size,canonical:C.size},
 noncanonicalRepresentative:hex(noncanonical),oppositeFacesPerNoncanonical:[...oppositeCounts][0],
 canonicalRepresentative:hex(canonical),canonicalComplement:hex(comp),
 canonicalFaceIntersectionCounts:facesByCount.map(a=>a.length),boundaryEdges:boundary.length,
 complementEdges:complementEdges.length,connectedComplementEqualityConstraints:reached.size,
 matchingProfiles,holderRows,kernelChecked:false,unrestrictedRootVerified:false};
process.stdout.write(JSON.stringify(summary,null,2)+'\n');
