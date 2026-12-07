'use strict';
const assert = require('node:assert/strict');

const edgeEnds=[[0,1],[0,2],[0,3],[1,2],[1,3],[2,3]];
const stars=Array.from({length:4},(_,v)=>edgeEnds.map((pair,i)=>pair.includes(v)?i:-1).filter(i=>i>=0));
const cardinality=x=>{let result=0;while(x){x&=x-1;result++;}return result;};
const triples=Array.from({length:8},(_,i)=>i);
const patterns=[];
for(let mask=0;mask<256;mask++) {
  const lines=triples.filter(t=>mask&(1<<t));
  if(lines.length<=1 || (lines.length===2 && cardinality(lines[0]^lines[1])>=2)) patterns.push(mask);
}
assert.equal(patterns.length,25);

// Generate the actions of six independent ray-endpoint flips and the
// three adjacent transpositions of the four rooted planes.
const radix=patterns.length, actions=[];
for(let op=0;op<9;op++) {
  const permutation=[0,1,2,3];
  if(op>=6) [permutation[op-6],permutation[op-5]]=[permutation[op-5],permutation[op-6]];
  const edgeImage=edgeEnds.map(ends=>edgeEnds.findIndex(other=>ends.every(v=>other.includes(permutation[v]))));
  const action=stars.map((incident,v)=>patterns.map(mask=>{
    let image=0;
    for(const t of triples) if(mask&(1<<t)) {
      let to=0;
      incident.forEach((edge,j)=>{
        const endpoint=((t>>j)&1)^Number(op<6&&op===edge);
        to|=endpoint<<stars[permutation[v]].indexOf(edgeImage[edge]);
      });
      image|=1<<to;
    }
    const index=patterns.indexOf(image);assert.ok(index>=0);
    return index*radix**permutation[v];
  }));
  actions.push(action);
}

function digitList(code) {
  return Array.from({length:4},()=>{const index=code%radix;code=Math.floor(code/radix);return index;});
}
function markedFaces(pattern,signs) {
  let total=0;
  for(let v=0;v<4;v++) {
    let triple=0;
    stars[v].forEach((edge,j)=>{triple|=((signs>>edge)&1)<<j;});
    if(pattern[v]&(1<<triple))total++;
  }
  return total;
}

// Independently close all triples on the common root and twelve shared
// endpoints. Three noncollinear points in a rooted plane force that whole plane.
const rayMasks=edgeEnds.map((_,e)=>1+(1<<(2*e+1))+(1<<(2*e+2)));
const planeMasks=stars.map(star=>star.reduce((m,e)=>m|rayMasks[e],0));
const weights=Array.from({length:8192},(_,m)=>cardinality(m));
const seeds=[];
for(let x=0;x<13;x++)for(let y=0;y<x;y++)for(let z=0;z<y;z++)seeds.push((1<<x)|(1<<y)|(1<<z));
function forbiddenByClosure(pattern) {
  const lines=rayMasks.slice();
  for(let v=0;v<4;v++)for(const t of triples) if(pattern[v]&(1<<t))
    lines.push(stars[v].reduce((mask,e,j)=>mask|(1<<(1+2*e+((t>>j)&1))),0));
  const lineSet=new Set(lines);
  for(const seed of seeds) {
    let hull=seed,previous;
    do {
      previous=hull;
      for(const line of lines) if(weights[hull&line]>=2)hull|=line;
      for(const plane of planeMasks) {
        const part=hull&plane;
        if(weights[part]<3 || lineSet.has(part))continue;
        if(hull&~plane)return true;
        hull|=plane;
      }
    } while(hull!==previous);
  }
  return false;
}

const visited=new Uint8Array(radix**4);
const completions=[0,0,0],differences={};
let classes=0,forbiddenClasses=0,forbiddenPatterns=0;
for(let code=0;code<visited.length;code++) {
  if(visited[code])continue;
  let orbit=0;const queue=[code];visited[code]=1;
  while(queue.length) {
    const digits=digitList(queue.pop());orbit++;
    for(const action of actions) {
      const image=digits.reduce((value,d,v)=>value+action[v][d],0);
      if(!visited[image]){visited[image]=1;queue.push(image);}
    }
  }
  classes++;
  const pattern=digitList(code).map(index=>patterns[index]);
  const counts=Array.from({length:64},(_,bits)=>markedFaces(pattern,bits));
  const forbidden=counts.includes(3);
  assert.equal(forbidden,forbiddenByClosure(pattern));
  if(forbidden){forbiddenClasses++;forbiddenPatterns+=orbit;continue;}
  const full=counts.map((count,i)=>count===4?i:-1).filter(i=>i>=0);
  assert.ok(full.length<=2);completions[full.length]+=orbit;
  if(full.length===2) {
    const distance=cardinality(full[0]^full[1]);
    differences[distance]=(differences[distance]||0)+orbit;
  }
}
assert.equal(classes,409);assert.equal(forbiddenClasses,275);assert.equal(forbiddenPatterns,296864);
assert.deepEqual(completions,[74945,17856,960]);
const fourCycles=12*10-66, quadrangles=143*15*fourCycles/3;
assert.equal(quadrangles,38610);
console.log(JSON.stringify({labeledSignatures:visited.length,symmetryClasses:classes,
  forbiddenClasses,forbiddenLabeled:forbiddenPatterns,
  admissibleLabeledByNumberOfFullSignings:completions,distancesWhenTwo:differences,
  minimumFourCyclesPerPencilPair:fourCycles,minimumQuadranglesPerRoot:quadrangles,
  minimumQuadranglesAllRoots:133*quadrangles,globalFullSigningsAtNoncyclicZero:120*13*1463,
  globalFullSigningDecreasePerNoncyclicPlane:600},null,2));
