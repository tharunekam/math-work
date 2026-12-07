#!/usr/bin/env node
// LSB is the immediate eastern neighbor. Each tick needs one more eastern bit.
function step(row, boundary) {
  return ((row << 1) | boundary) ^ (row | (row >>> 1));
}
function trace(row, boundary, length) {
  const result = [];
  for (let time = 0; time < length; time++) {
    result.push(row & 3);
    row = step(row, boundary);
  }
  return result;
}
const survivors = [];
for (let depth = 0; depth <= 9; depth++) {
  let count = 0, witness = null;
  for (let row = 0; row < 2 ** (depth + 2); row++) {
    if (trace(row, 1, depth + 1).every(pair => pair !== 2)) {
      count++;
      witness = row;
    }
  }
  survivors.push({ depth, count, witness });
}
function worst(boundary, length) {
  let maximum = -1, witness;
  for (let row = 0; row < 2 ** (length + 1); row++) {
    if (boundary === 0 && (row & 3) === 0) continue;
    const pairs = trace(row, boundary, length);
    const cost = pairs.filter(pair => (pair >> 1) !== boundary).length;
    if (cost > maximum) {
      maximum = cost;
      witness = { row, east2: pairs.map(pair => pair >> 1).join("") };
    }
  }
  return { maximum, witness };
}
const result = { survivors, whiteBoundary: worst(0,10), blackBoundary: worst(1,9) };
if (result.survivors.map(x=>x.count).join() !== "3,5,9,15,25,33,50,52,56,0" ||
  result.whiteBoundary.maximum !== 6 || result.blackBoundary.maximum !== 7)
  throw new Error("finite check failed");


// The height and potential proofs allow the final eastern input to vary freely.
const H = [2,1,0,5,4,9,0,7,6,1,0,7,8,5,0,3,2,1,0,9,4,5,0,3,6,1,0,7,8,5,0,3];
const P = [[2,1,0,3,3,7,0,5,5,1,0,5,6,4,0,2,2,1,0,6,3,4,0,2,5,1,0,5,6,4,0,2],[4,1,6,1,2,0,6,3,6,2,4,5,2,0,2,4,4,3,3,1,2,0,2,4,4,4,6,3,6,0,2,2,4,1,5,1,2,0,4,5,4,2,4,3,4,0,2,2,4,3,3,1,2,0,2,4,2,4,6,3,6,0,2,2]];
for (let color=0; color<=1; color++) {
  const table=P[color], size=table.length;
  for (let s=0;s<size;s++) for(let b=0;b<2;b++) for (let e=0;e<2;e++) {
    const next=step(s+size*e,b)&(size-1);
    const cost=Number((s>>1&1)===color);
    if (cost+table[next]>6*Number(b===color)+table[s]) throw new Error('invalid potential');
    if (color===0 && b===1 && (H[next]>Math.max(0,H[s]-1) ||
       (H[s]===0)!==((s&3)===2))) throw new Error('invalid height');
  }
}
let u=89,v=873,west2;
for(let j=1;j<=155;j++) {
  const w=((u>>1)|((u&1)<<9))^(u|v);
  v=u; u=w;
  if (j===2) west2=u;
  if (j<155 && u===89 && v===873) throw new Error('incorrect spatial period');
}
if(u!==89 || v!==873 || west2!==1015) throw new Error('periodic witness failed');
result.periodicWitness={spatialPeriod:155,temporalPeriod:10,easternWord:89,westernWord:west2};
console.log(JSON.stringify(result,null,2));
