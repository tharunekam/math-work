"use strict";
function parityMask(horizon) {
  const p = new Uint8Array(horizon + 1);
  p[0] = 1;
  for (let weight = 2; weight <= 9; ++weight)
    for (let d = horizon; d >= weight; --d) p[d] ^= p[d - weight];
  return Array.from(p, (v, i) => v ? i : -1).filter(i => i >= 0);
}
function elementaryFlip(rawRows, target, weight, degree, horizon) {
  const rows = rawRows.map(row => row.split(""));
  const output = target.slice();
  function flip(row, j) { rows[row][j] = rows[row][j] === "+" ? "-" : "+"; }
  if (weight === 0) {
    if (Math.abs(target[degree]) !== 1) throw Error("output bit absent");
    output[degree] *= -1;
    for (const offset of parityMask(horizon)) if (degree + offset <= horizon)
      flip(0, degree + offset - 1);
  } else {
    if (weight < 2 || weight > 9 || degree % weight) throw Error("invalid factor bit");
    flip(weight - 1, degree / weight - 1);
    for (let offset = 0; offset < weight && degree + offset <= horizon; ++offset)
      flip(0, degree + offset - 1);
  }
  return {rows: rows.map(row => row.join("")), output};
}
// Move sets are enumerated chronologically. The first row is reconstructed from the
// modulo-four masks at every level. All target assignments matching the reference
// except at chosen nonzero output bits are included.
function modularNeighborhood(input, referenceOutput, horizon, radius, nodeLimit, keep = 4) {
  const offset = parityMask(horizon);
  const rows = input.map((s,i) => {
    if (s.length < Math.floor(horizon/(i+1))) throw Error("incomplete modular reference");
    return s.slice(0,Math.floor(horizon/(i+1)));
  });
  const product = require("./enumerate-tail").product;
  const reference = product(rows,horizon);
  if (reference.some((x,i) => (x-referenceOutput[i])%4)) throw Error("invalid modular reference");
  const a = Array.from({length:9},()=>new Int8Array(horizon+1));
  const p = Array.from({length:9},()=>new Int32Array(horizon+1));
  a.forEach(row=>row[0]=1); p.forEach(row=>row[0]=1);
  const original = a.map((row,i)=>Int8Array.from(row,(_,d)=> d===0?1:d%(i+1)?0:rows[i][d/(i+1)-1]==="+"?1:-1));
  const scheduled = new Uint8Array(horizon+1), slots=[], actions=[];
  for(let d=1;d<=horizon;d++){
    slots[d]=[];for(let w=2;w<=9;w++)if(d%w===0)slots[d].push(w);
    if(referenceOutput[d])slots[d].push(0);
    actions[d]=[];
    for(let mask=0;mask<(1<<slots[d].length);mask++){
      const changed=slots[d].filter((w,j)=>(mask>>j)&1);
      if(changed.length<=radius)actions[d].push(changed);
    }
  }
  let nodes=0,flat=0,maxDegree=0; const witnesses=[],edits=[];
  function toggle(d,w){
    if(w===0){for(const k of offset)if(k+d<=horizon)scheduled[d+k]^=1;}
    else for(let k=0;k<w&&d+k<=horizon;k++)scheduled[d+k]^=1;
  }
  function dfs(d,remaining){
    if(++nodes>nodeLimit)return;
    maxDegree=Math.max(maxDegree,d-1);
    if(d>horizon){flat++;
      if(witnesses.length<keep){
        const words=a.map((row,i)=>Array.from({length:Math.floor(horizon/(i+1))},(_,j)=>row[(i+1)*(j+1)]===1?"+":"-").join(""));
        witnesses.push({rows:words,edits:edits.slice(),coefficients:require("./enumerate-tail").checkBigInt(words,horizon)});
      }return;
    }
    const cross=new Int32Array(9);
    for(let i=1;i<9;i++)for(let k=i+1;k<d;k+=i+1)cross[i]+=a[i][k]*p[i-1][d-k];
    for(const changed of actions[d]){
      if(changed.length>remaining)continue;
      for(const w of changed)toggle(d,w);
      a[0][d]=scheduled[d]?-original[0][d]:original[0][d];
      for(let i=1;i<9;i++)a[i][d]=changed.includes(i+1)?-original[i][d]:original[i][d];
      let value=0;
      for(let i=0;i<9;i++){value+=a[i][d]+cross[i];p[i][d]=value;}
      const goal=changed.includes(0)?-referenceOutput[d]:referenceOutput[d];
      if((value-goal)%4!==0)throw Error("basis failed to preserve modulus four");
      if(value===goal){
        for(const w of changed)edits.push([w,d]);
        dfs(d+1,remaining-changed.length);
        for(const w of changed)edits.pop();
      }
      for(const w of changed)toggle(d,w);
      if(nodes>nodeLimit)break;
    }
  }
  dfs(1,radius);
  return {radius,nodes,flat,maxDegree,exhausted:nodes<=nodeLimit,witnesses};
}
if(typeof module!=="undefined") module.exports={parityMask,elementaryFlip,modularNeighborhood};