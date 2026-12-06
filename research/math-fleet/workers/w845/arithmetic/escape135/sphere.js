"use strict";

const fs=require("node:fs");

function makeProjection(seed,held) {
  if(!Number.isInteger(held)||held%2!==1||held<1||held>151)
    throw Error("expected an odd positive horizon at most 151");
  const weights=[1,3,5,7,9],half=(held-1)/2;
  const parity=new Uint8Array(held+1),four=new Int32Array(half+1);
  parity[0]=four[0]=1;
  for(let k=1;k<=9;++k)for(let d=k;d<=held;++d)parity[d]^=parity[d-k];
  for(let k=1;k<=4;++k)for(let d=k;d<=half;++d)four[d]+=four[d-k];
  let oddBound=Array(held+1).fill(0);oddBound[0]=1;
  for(const k of weights)for(let d=k;d<=held;++d)oddBound[d]+=oddBound[d-k];
  if(3**6*Math.max(...oddBound)>2147483647)throw Error("increase arithmetic precision");
  const cof=Array(32);
  // cof[mask] is the dense product of all unchanged odd rows except mask.
  for(let mask=0;mask<32;++mask){
    let q=new Int32Array(held+1);q[0]=1;
    for(const [a,k]of weights.entries()){
      if((mask>>a)&1)continue;
      const w=seed[k-1];
      if(w.length<Math.floor(held/k)||!/^[+-]+$/.test(w))throw Error("invalid sign word");
      const next=new Int32Array(q);
      for(let j=1;j*k<=held;++j){
        const s=w[j-1]==="+"?1:-1;
        for(let n=j*k;n<=held;++n)next[n]+=s*q[n-j*k];
      }
      q=next;
    }
    cof[mask]=q;
  }
  function product(edits) {
    const q=new Int32Array(cof[0]);
    function terms(start,shift,mask,factor) {
      for(let i=start;i<edits.length;++i){
        const {a,d,delta}=edits[i],bit=1<<a;
        if(mask&bit||shift+d>held)continue;
        const dest=shift+d,nextMask=mask|bit,value=factor*delta;
        for(let n=dest;n<=held;++n)q[n]+=value*cof[nextMask][n-dest];
        terms(i+1,dest,nextMask,value);
      }
    }
    terms(0,0,0,1);
    return q;
  }
  function viability(edits) {
    const q=product(edits);
    let states=[[1]];
    for(let m=1;m<=half;++m){
      const next=[];
      for(const g of states){
        let even=0,odd=0;
        for(let j=1;j<=m;++j){
          even+=q[2*j]*g[m-j];
          odd+=q[2*j+1]*g[m-j];
        }
        const p=parity[2*m];
        for(let c=-p;c<=p;c+=2){
          const value=c-even;
          if(Math.abs(value)>four[m]||Math.abs(odd+q[1]*value)!==parity[2*m+1])
            continue;
          next.push([...g,value]);
        }
      }
      if(!next.length)return {through:2*m,choices:0};
      states=next;
    }
    return {through:held,choices:states.length};
  }
  function sites(cut) {
    const out=[];
    for(let d=1;d<=cut;++d)for(const [a,k] of weights.entries()){
      if(d%k!==0)continue;
      const j=d/k;
      out.push({d,a,k,j,delta:seed[k-1][j-1]==="+"?-2:2});
    }
    return out;
  }
  return {viability,sites,product};
}

function choose(n,k) {
  if(k>n||k<0)return 0;
  let v=1;
  for(let j=1;j<=k;++j)v=v*(n-j+1)/j;
  if(!Number.isSafeInteger(v))throw Error("combination count overflow");
  return v;
}

function sphere(seed,request) {
  const {held,cut,changes,parts=1,shard=0}=request;
  if(!Number.isInteger(changes)||changes<1||changes>6||
     !Number.isInteger(cut)||cut<1||cut>held||!Number.isInteger(parts)||
     parts<1||!Number.isInteger(shard)||shard<0||shard>=parts)
    throw Error("invalid search request");
  const {viability,sites:makeSites}=makeProjection(seed,held),sites=makeSites(cut),edits=[];
  const accepted=[];let checked=0,pruned=0,testedNodes=0,target=0;
  function go(start,left) {
    ++testedNodes;
    const state=viability(edits);
    if(left===0){
      ++checked;
      if(state.choices)accepted.push({edits:edits.map(v=>[v.k,v.j]),outputs:state.choices});
      return;
    }
    for(let i=start;i+left<=sites.length;++i){
      // If the check at odd degree h failed, signs of greater weight cannot
      // affect that prefix. A change at h itself can still repair it.
      if(!state.choices&&sites[i].d>state.through+1){
        pruned+=choose(sites.length-i,left);
        break;
      }
      edits.push(sites[i]);go(i+1,left-1);edits.pop();
    }
  }
  for(let i=shard;i+changes<=sites.length;i+=parts){
    target+=choose(sites.length-i-1,changes-1);
    edits.push(sites[i]);go(i+1,changes-1);edits.pop();
  }
  if(checked+pruned!==target)throw Error("incomplete sphere partition");
  return {request,sites:sites.length,target,testedNodes,checked,pruned,accepted};
}
module.exports={makeProjection,sphere};
if(require.main===module){
  const seed=JSON.parse(fs.readFileSync(process.argv[2],"utf8")).rows;
  console.log(JSON.stringify(sphere(seed,JSON.parse(fs.readFileSync(process.argv[3],"utf8")))));
}
