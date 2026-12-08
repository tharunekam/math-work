"use strict";

// Row-major incidence masks. Fix the common height that retains the largest
// sum of full fiber sizes among rows containing it.
function incidence(rows, heights) {
  let count = 0;
  let equality = 0;
  let nonemptyEquality = 0;
  let nonconstantWitness = null;
  for (let mask = 0; mask < 2 ** (rows * heights); mask++) {
    const cells = Array.from({length: rows}, (_, i) =>
      Array.from({length: heights}, (_, y) => (mask >>> (i * heights + y)) & 1));
    const degrees = cells.map(c => c.reduce((a, b) => a + b, 0));
    const sum = degrees.reduce((a, b) => a + b, 0);
    const squareSum = degrees.reduce((a, b) => a + b*b, 0);
    const score = Array.from({length: heights}, (_, y) =>
      cells.reduce((a, c, h) => a + c[y]*degrees[h], 0));
    if (score.reduce((a, b) => a+b, 0) !== squareSum) throw Error("Fubini");
    const max = Math.max(...score);
    if (sum*sum > rows*squareSum || squareSum > heights*max) throw Error("pinned height");
    if (sum*sum === rows*heights*max) {
      equality++;
      if (sum > 0) nonemptyEquality++;
    }
    if (new Set(score).size > 1 && new Set(degrees).size > 1 && !nonconstantWitness && sum >= 2*rows)
      nonconstantWitness = {mask, degrees, score};
    count++;
  }
  return {rows, heights, count, equality, nonemptyEquality, nonconstantWitness};
}

function decompose(p, dim, seed) {
  const mod = n => ((n % p) + p) % p;
  let random = seed;
  const next = () => { random = (Math.imul(random,1664525)+1013904223) >>> 0; return random % p; };
  const points = Array.from({length:p**dim}, (_,i) =>
    Array.from({length:dim}, (_,j)=>Math.floor(i/(p**j))%p));
  const ix = x=>x.reduce((a,b,i)=>a+b*(p**i),0);
  const values = points.map(()=>Array.from({length:p},next));
  const full=(1<<dim)-1;
  let equations=0, invariances=0;
  function term(o,x,z,mask) {
    const vertex=x.map((v,i)=> mask&(1<<i) ? v : o[i]);
    let n=0; for(let j=0;j<dim;j++) n+=Number(Boolean(mask&(1<<j)));
    return mod((dim-n)%2 ? -values[ix(vertex)][z] : values[ix(vertex)][z]);
  }
  function mixed(o,x,z) {let v=0;for(let mask=0;mask<=full;mask++) v+=term(o,x,z,mask);return mod(v);}
  function face(o,x,z,i) {
    let v=0;
    for(let mask=0;mask<full;mask++) {
      let first=0;while(mask&(1<<first))first++;
      if(first===i)v-=term(o,x,z,mask);
    }
    return mod(v);
  }
  for(const o of points)for(const x of points)for(let z=0;z<p;z++) {
    const faces=Array.from({length:dim},(_,i)=>face(o,x,z,i));
    for(let i=0;i<dim;i++)for(let t=0;t<p;t++) {
      const update=x.slice();update[i]=t;
      if(face(o,update,z,i)!==faces[i])throw Error("missing-coordinate face");
      invariances++;
    }
    for(let y=0;y<p;y++) {
      const base=mixed(o,x,y),chart=mod(mixed(o,x,z)-base);
      if(mod(chart+base+faces.reduce((a,b)=>a+b,0))!==values[ix(x)][z])throw Error("reconstruction");
      equations++;
    }
  }
  return {p,dim,seed,equations,invariances};
}
const result = {
  incidence: [[1,4],[2,4],[3,4],[4,4],[3,5]].map(([r,h])=>incidence(r,h)),
  geometry: [[3,2],[3,3],[5,2],[2,4]].map(([p,d])=>decompose(p,d,138)),
};
if(typeof module!=="undefined")console.log(JSON.stringify(result,null,2));
