"use strict";
const assert = require("node:assert/strict");
const {totients} = require("./optimal-witness-boxes.cjs");
const old = require("./three-coordinate-bounds.json");
const limit=1000000, maxY=1980, maxZ=1413;
const exceptional=[2,6,20,26,40,82,89,105,305,416,470,725,6135,25430,90285];
const key=p=>[p.x,p.y,p.z].join(",");
function directBox(phi, xMax, yMax, zMax) {
  const seen=new Uint8Array(limit+1), firstZ=new Uint16Array(limit+1), twoZ=new Uint8Array(limit+1);
  let triples=0;
  for(let x=0;x<=xMax;x++) for(let y=1;y<=yMax;y++){
    const base=x**4+y*phi[y];
    for(let z=1,n=base+1;z<=zMax && n<=limit;n+=++z){
      triples++;
      if(seen[n]<2)seen[n]++;
      if(!firstZ[n])firstZ[n]=z; else if(firstZ[n]!==z)twoZ[n]=1;
    }
  }
  const deficient=[], sameZ=[];
  for(let n=2;n<=limit;n++){
    if(seen[n]<2)deficient.push(n);
    else if(!twoZ[n])sameZ.push([n,firstZ[n]]);
  }
  return {x:xMax,y:yMax,z:zMax,triples,deficient,sameZ};
}
function rows(n,phi) {
  const out=[];
  for(let x=0;x<=31;x++)for(let y=1;y<=maxY;y++){
    const d=8*(n-x**4-y*phi[y])+1;
    if(d<9)continue;
    const s=Math.floor(Math.sqrt(d));
    if(s*s===d)out.push([x,y,(s-1)/2]);
  }
  return out;
}
function main(){
  const phi=totients();
  // These are the two changes relative to the distinct-z sufficient boxes.
  const new30=[[1282,910],[1356,894]];
  const direct=new30.map(([y,z])=>directBox(phi,30,y,z));
  for(const b of direct)assert.deepEqual(b.deficient,exceptional);
  const challenges=[...new Set([992130,...old.slices.flatMap(s=>[...s.requiresY,...s.requiresZ].flatMap(r=>r.criticalN))])];
  assert(challenges.every(n=>!exceptional.includes(n)));
  const table=new Map(challenges.map(n=>[n,rows(n,phi)]));
  const lowX=table.get(992130).filter(([x])=>x<=17);
  assert.deepEqual(lowX,[[0,573,1244]]);
  const singletonRows=exceptional.map(n=>[n,rows(n,phi)]);
  assert(singletonRows.every(([,a])=>a.length===1));
  const extra=[3,5,480].map(n=>[n,rows(n,phi)]);
  const slices=[], minima=[], failure=[];
  for(const s of old.slices){
    const x=s.x;
    const f=s.frontier.map(([y,z])=>x===30 && y===1282 && z===948 ? new30[0]
      : x===30 && y===1362 && z===894 ? new30[1] : [y,z]);
    for(const [y,z] of f){
      // All old corners have two distinct z on the ordinary inputs. Only
      // their three explicitly separated n require a check of actual triples.
      assert(singletonRows.every(([,[[i,j,k]]])=>i<=x&&j<=y&&k<=z));
      assert(extra.every(([,a])=>a.filter(([i,j,k])=>i<=x&&j<=y&&k<=z).length>=2));
      if(!minima.some(p=>p.x<=x&&p.y<=y&&p.z<=z))minima.push({x,y,z});
    }
    assert(f.every(([y,z],i)=>!i||(f[i-1][0]<y&&z<f[i-1][1])));
    const maxBad=f.map(([y],i)=>[y-1,i?f[i-1][1]-1:maxZ]).concat([[maxY,f.at(-1)[1]-1]]);
    for(const [y,z] of maxBad){
      const n=challenges.find(n=>table.get(n).filter(([i,j,k])=>i<=x&&j<=y&&k<=z).length<2);
      assert(n!==undefined,`no obstruction for ${x},${y},${z}`);
      const triples=table.get(n).filter(([i,j,k])=>i<=x&&j<=y&&k<=z);
      failure.push({x,y,z,n,triples});
    }
    slices.push({x,frontier:f});
  }
  const obsolete=old.minima.filter(p=>!minima.some(q=>key(p)===key(q)));
  const added=minima.filter(p=>!old.minima.some(q=>key(p)===key(q)));
  assert.equal(failure.length,130);assert.equal(minima.length,83);
  return {limit,lowX,singletonRows,direct,obstruction997170:rows(997170,phi),slices,minima,obsolete,added,failure};
}
if(require.main===module)process.stdout.write(JSON.stringify(main(),null,2)+"\n");
module.exports=main;
