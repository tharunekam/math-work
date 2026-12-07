"use strict";
function check(ok, reason) {
  if (!ok) throw Error(reason);
}
function sums(values, h) {
  const seen = new Set();
  function visit(start, left, total) {
    if (left === 0) {
      const key = String(total);
      if (seen.has(key)) return false;
      seen.add(key);
      return true;
    }
    for (let i=start; i<values.length; i++) {
      if (!visit(i,left-1,total+values[i])) return false;
    }
    return true;
  }
  return visit(0,h,0n);
}
function example(m) {
  const base=16n, J=3*m+3, K=3*m+1;
  const blocks=new Map();
  const roles=[];
  for(let r=1;r<=m;r++) {
    const h=r, i=K-r, z=base**BigInt(h), x=base**BigInt(i);
    const y=base**BigInt(J)+x+z;
    blocks.set(h,[z]);
    blocks.set(i,[x]);
    roles.push({i,h,x,z,y});
  }
  blocks.set(J,roles.map(r=>r.y));
  const raw=Array.from(blocks.values()).flat();
  check(sums(raw,2),"raw pair collision");
  const radixUnit=16n*(1n+raw.reduce((m,v)=>m>v?m:v,0n));
  const source=[];
  for(const [i,block] of blocks) {
    const origin=radixUnit*4n**BigInt(i);
    source.push(origin,...block.map(x=>origin+4n*x+1n));
  }
  check(sums(source,3),"source triple collision");
  let constraints=0;
  for(const u of roles)for(const v of roles)if(u.i<v.i){
    check(u.x+u.z+v.y===v.x+v.z+u.y,"missing raw relation");
    check(u.i+u.h===v.i+v.h,"nonaffine index pair");
    constraints++;
  }
  return {m,blocks:blocks.size,raw_sites:raw.length,source_sites:source.length,
          affine_tag_collisions:constraints,raw_sidon:true,source_B3:true};
}
const replay=Array.from({length:11},(_,i)=>example(i+2));
console.log(JSON.stringify(replay,null,2));