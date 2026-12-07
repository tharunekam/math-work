// Enumerate the parameters remaining after the real period cutoff, and independently test the
// single-vertex angular deletion theorem on all subsets of cyclic groups through order 17.
import assert from "node:assert/strict";
const results={};
for(let e=0;e<=1;e++) {
  let tested=0,removal=0,before=0;
  for(let k=2;4*k+e<=51;k++) {
    const n=6*k+2*e;
    for(let h=4*k+e;h<=n;h++) for(let t=h;t<=Math.min(n,51);t++) {
      assert(3*n<5*h && 2*Math.floor((n-1)/3)<h && t+2<2*h);
      const old=Math.floor(t/2);
      for(let s=old;s<=3*k+e;s++) {
        tested++;
        if(2*s<h+old) before++;
        else {
          assert.equal(h,4*k+e);
          assert.equal(s,3*k+e);
          assert(n-1>h+1 && 2*(s-1)<h+old);
          removal++;
        }
      }
    }
  }
  results[2*e]={admissible:tested,already_strict:before,singleton_deletion:removal};
}
let groups=0,subsets=0,eligible=0,erasures=0;
for(let t=1;t<=17;t++){
  groups++;
  const N=1<<t, quot=new Uint32Array(N),size=new Uint8Array(N);
  for(let mask=1;mask<N;mask++){
    const bit=mask&-mask,i=31-Math.clz32(bit),rest=mask^bit;
    size[mask]=1+size[rest];
    let q=quot[rest]|1;
    for(let z=rest;z;z&=z-1){
      const j=31-Math.clz32(z&-z),d=j-i;
      q|=(1<<d)|(1<<(t-d));
    }
    quot[mask]=q;
  }
  for(let mask=1;mask<N;mask++){
    subsets++;
    if(size[quot[mask]]+3>2*size[mask])continue;
    eligible++;
    for(let z=mask;z;z&=z-1){
      assert.equal(quot[mask^(z&-z)],quot[mask]);
      erasures++;
    }
  }
}
console.log(JSON.stringify({finite_order_cutoff:51,even_residues:results,cyclic_groups:groups,nonempty_subsets:subsets,heavy_subsets:eligible,prescribed_vertex_deletions:erasures}));
