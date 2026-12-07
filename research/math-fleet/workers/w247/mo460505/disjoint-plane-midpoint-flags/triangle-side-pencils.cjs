'use strict';
const assert = require('node:assert/strict');

const starter = [[0,2,2],[0,8,8],[1,1,2],[1,7,8],[2,1,3],[2,2,4],[3,0,3],[3,8,11],[4,0,4],[4,7,11]];
const edges = [[0,1],[1,2],[2,0]];
const cyclic = [];
for(let x=0;x<13;x++) for(const line of [[0,1,4],[0,2,7]])
  cyclic.push(line.map(p=>(p+x)%13));

function pairTable(lines,n) {
  const product = Array.from({length:n},()=>Array(n).fill(-1));
  for(const [a,b,c] of lines) for(const [x,y,z] of [[a,b,c],[b,c,a],[c,a,b]]) {
    assert.ok(product[x][y] === -1 || product[x][y] === z);
    product[x][y]=z; product[y][x]=z;
  }
  return product;
}

const local=pairTable(cyclic,13);
const faces=[];
for(let i=0;i<12;i++) for(const [d,e,f] of starter) {
  assert.equal((d+e)%12,f);
  faces.push([i,(i+d)%12,(i+f)%12]);
}
const fib = (side,vertex) => faces.map((row,index)=>[row,index+13])
  .filter(([row])=>row[side]===vertex).map(x=>x[1]);
const thirdVertex = [[2,1],[0,2],[1,0]];
function partner(side,index,whichAnchor) {
  const row=faces[index-13], other=thirdVertex[side][whichAnchor];
  const matches=fib(side,row[side]).filter(point=>point!==index&&faces[point-13][other]===row[other]);
  assert.equal(matches.length,1);
  return matches[0];
}

// The two prescribed colors on ten points make alternating even cycles.
// Map their colored cycles to the cyclic STS(13) before assigning its remaining lines.
function extendSide(side,v) {
  const target=fib(side,v), [a,b]=edges[side];
  for(let x=0;x<13;x++) for(let y=0;y<13;y++) {
    if(x===y) continue;
    const anchored=new Map([[x,a],[y,b],[local[x][y],local[a][b]]]);
    const used=new Set(anchored.values()), oldAnchors=[x,y];
    function place(map,taken) {
      if(map.size===13) return map;
      const u=Array.from({length:13},(_,j)=>j).find(j=>!map.has(j));
      for(const newPoint of target) {
        if(taken.has(newPoint)) continue;
        const next=new Map(map),takenNext=new Set(taken),queue=[[u,newPoint]];
        let valid=true;
        while(queue.length && valid) {
          const [s,t]=queue.pop();
          if(next.has(s)) {valid=next.get(s)===t;continue;}
          if(takenNext.has(t)) {valid=false;continue;}
          next.set(s,t);takenNext.add(t);
          for(let z=0;z<2;z++) queue.push([local[s][oldAnchors[z]],partner(side,t,z)]);
        }
        if(valid) {const result=place(next,takenNext);if(result)return result;}
      }
    }
    const map=place(anchored,used);
    if(map) return cyclic.map(row=>row.map(k=>map.get(k)));
  }
  throw Error('No cyclic STS(13) extension for the two matching colors');
}

const planeSets=[new Set(cyclic.flat())];
const assignedPlanes=[cyclic];
const lines=new Map();
function register(row) {const t=row.slice().sort((a,b)=>a-b);lines.set(t.join(','),t);}
cyclic.forEach(register);
for(let side=0;side<3;side++) for(let v=0;v<12;v++) {
  const block=extendSide(side,v);
  assert.equal(block.length,26);
  const points=new Set(block.flat());assert.equal(points.size,13);
  planeSets.push(points);assignedPlanes.push(block);block.forEach(register);
}
const all=pairTable([...lines.values()],133);
const distributions={};
for(let i=0;i<37;i++) for(let j=0;j<i;j++) {
  const shared=[...planeSets[i]].filter(x=>planeSets[j].has(x));
  distributions[shared.length]=(distributions[shared.length]||0)+1;
  if(shared.length===3) assert.equal(all[shared[0]][shared[1]],shared[2]);
  else assert.equal(shared.length,1);
}

function edge(side,x,y) {
  const next=(side+1)%3;
  return faces.some(row=>row[side]===x&&row[next]===y);
}
const planted=new Set(faces.map(row=>row.join(',')));
let cliqueCount=0;
const missing=[];
for(let i=0;i<12;i++)for(let j=0;j<12;j++)for(let k=0;k<12;k++) {
  if(edge(0,i,j)&&edge(1,j,k)&&edge(2,k,i)) {
    cliqueCount++;
    if(!planted.has([i,j,k].join(',')))missing.push([i,j,k]);
  }
}
const splitLinks=[];
for(let side=0;side<3;side++) {
  let split=0;
  for(let v=0;v<12;v++) {
    const pts=fib(side,v), seen=new Set(), todo=[pts[0]];
    while(todo.length) {
      const p=todo.pop();if(seen.has(p))continue;seen.add(p);
      todo.push(partner(side,p,0),partner(side,p,1));
    }
    assert.ok([4,6,10].includes(seen.size));
    if(seen.size<10)split++;
  }
  splitLinks.push(split);
}
assert.equal(lines.size,746);assert.equal(cliqueCount,156);assert.equal(missing.length,36);
assert.deepEqual(distributions,{1:252,3:414});

// A complete triangle in a Steiner partial system forces at least its known closure.
function closure(points, product=all) {
  const out=points.slice(), seen=new Set(out);
  for(let j=0;j<out.length;j++) for(let i=0;i<j;i++) {
    const p=product[out[i]][out[j]];
    if(p!==-1&&!seen.has(p)) {seen.add(p);out.push(p);}
  }
  return out;
}
let large=0,first;
const hullSizes={};
for(const [i,j,k] of missing) {
  const p=[planeSets[i+1],planeSets[j+13],planeSets[k+25]];
  const bridges=p.map((q,index)=>[...q].filter(x=>p[(index+1)%3].has(x)));
  assert.ok(bridges.every(row=>row.length===3));
  for(const x of bridges[0])for(const y of bridges[1])for(const z of bridges[2]) {
    const hull=closure([x,y,z]);
    hullSizes[hull.length]=(hullSizes[hull.length]||0)+1;
    if(hull.length>13){large++;if(!first)first={input:[x,y,z],firstFourteen:hull.slice(0,14),hullSize:hull.length};}
  }
}
const fourPlanes=[2,8,28,34];
const fourLineTable=pairTable(fourPlanes.flatMap(id=>assignedPlanes[id]),133);
const restrictedHull=closure([1,23,17],fourLineTable);
assert.ok(restrictedHull.length>=14);
console.log(JSON.stringify({starter,points:133,completeLocalPlanes:37,distinctTriples:lines.size,
  planePairIntersectionCounts:distributions,plantedFaces:faces.length,triangularCliques:cliqueCount,
  nonfacialCliques:missing.length,splitLinksPerSide:splitLinks,
  checkedTransversalTriples:27*missing.length,forcedClosureSizes:hullSizes,
  transversalClosuresLargerThanThirteen:large,firstExcessWitness:first||null, fourPlaneWitness:{planeIndices:fourPlanes,
    input:[1,23,17],knownHullSize:restrictedHull.length,firstFourteen:restrictedHull.slice(0,14)}},null,2));
