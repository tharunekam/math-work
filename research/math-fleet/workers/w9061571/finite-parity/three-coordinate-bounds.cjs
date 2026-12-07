"use strict";
const assert = require("node:assert/strict");
const {totients,scanByY,scanByZ} = require("./optimal-witness-boxes.cjs");
const N = 1_000_000;
const exceptional = new Set([0,1,2,3,5,6,20,26,40,82,89,105,305,416,470,480,725,6135,25430,90285]);

function leastX(phi) {
  const firstZ = new Uint16Array(N+1), diverse = new Uint8Array(N+1);
  const residuals = [];
  let missing = N+1-exceptional.size;
  for (let x=0; x**4<N; x++) {
    for (let y=1; y<phi.length; y++) {
      const base = x**4+y*phi[y];
      for (let z=1,n=base+1; n<=N; n+=++z) {
        if (diverse[n]) continue;
        if (!firstZ[n]) firstZ[n]=z;
        else if (firstZ[n]!==z) {
          diverse[n]=1;
          if (!exceptional.has(n)) missing--;
        }
      }
    }
    const r={x,missing};
    if (missing<=30) {
      r.values=[];
      for (let n=2;n<=N;n++) if (!diverse[n] && !exceptional.has(n)) r.values.push(n);
      assert.equal(r.values.length,missing);
    }
    residuals.push(r);
    if (!missing) return residuals;
  }
  throw Error("No feasible fourth-power bound");
}

function fixedX(x,phi) {
  const byY=scanByY(phi,x), byZ=scanByZ(phi,x);
  assert.equal(byY.total,byZ.total);
  const f=byY.frontier.map(r=>[r.y,r.z]);
  assert.deepEqual(f,byZ.frontier.map(r=>[r.y,r.z]).reverse());
  return {x,triples:byY.total,frontier:f,requiresZ:byY.frontier,requiresY:byZ.frontier};
}

function join(residuals,slices) {
  const start=residuals.at(-1).x;
  assert.equal(residuals.at(-1).missing,0);
  assert.deepEqual(slices.map(s=>s.x),Array.from({length:32-start},(_,i)=>i+start));
  const minima=[];
  for(const {x,frontier} of slices) for(const [y,z] of frontier) {
    if (!minima.some(p=>p.x<=x && p.y<=y && p.z<=z)) minima.push({x,y,z});
  }
  assert(minima.every((p,i)=>!minima.some((q,j)=>i!==j && q.x<=p.x && q.y<=p.y && q.z<=p.z)));
  return {residuals,slices,minima};
}

function main() {
  const phi=totients(), residuals=leastX(phi), slices=[];
  for (let x=residuals.at(-1).x;x<=31;x++) slices.push(fixedX(x,phi));
  return join(residuals,slices);
}
if(require.main===module) process.stdout.write(JSON.stringify(main(),null,2)+"\n");
module.exports={leastX,fixedX,join};
