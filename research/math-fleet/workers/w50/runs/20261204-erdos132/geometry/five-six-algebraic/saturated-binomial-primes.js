'use strict';
const {records}=require('./residue-scan.js');
const {lift,vanishes,rootsFor,specialize}=require('./saturated-first-primes.js');
function shiftedSum(dst,src,k,s){
  for(const [i,c] of src){const z=(dst.get(i+k)||0n)+BigInt(s)*c;if(z)dst.set(i+k,z);else dst.delete(i+k);}
}
function relation(U,n,s){if(!n)return s===1;return vanishes(U,new Map([[n,1n],[0,-BigInt(s)]]));}
function forms(model,U,B){
  const chars=B.H.slice(),candidates=rootsFor(model,U,B).map(([k,s])=>[k,s,1]);
  for(let i=0;i<B.H.length;i++)for(let j=0;j<i;j++)for(const sign of [-1,1])chars.push(B.H[i].map((v,k)=>v+sign*B.H[j][k]));
  for(let d=2;d<=4;d++)for(let k=-4;k<=4;k++)for(const s of [1,-1]){
    if(chars.some(([a,b])=>b!==0 && b%d===0 && relation(U,a+k*b/d,s===-1&&Math.abs(b/d)%2?-1:1)))candidates.push([k,s,d]);
  }
  return candidates;
}
function divisions(poly,forms,U){
  const deg=Math.max(...poly.map(z=>z[1]));
  let v=Array.from({length:deg+1},()=>new Map());
  for(const [a,b,c] of poly)v[b].set(a,BigInt(c));
  if(v.every(x=>vanishes(U,x)))return null;
  const ms=[];
  for(const [k,s,d] of forms){
    let count=0;
    while(v.length>d){
      const n=v.length-1,q=Array.from({length:n-d+1},()=>new Map()),r=v.map(x=>new Map(x));
      for(let j=n;j>=d;j--){q[j-d]=r[j];shiftedSum(r[j-d],r[j],k,s);}
      if(r.slice(0,d).some(x=>!vanishes(U,x)))break;
      count++;v=q;
    }
    ms.push(count);
  }
  return ms;
}
function prove(w,table,flags=w.fields){
  const B=records(w.model),U=lift(w.h),bad=forms(w.model,U,B),pool=w.retainedFactorIds??table.factors.map((_,i)=>i);
  const factors={bad,rows:pool.map(id=>({id,ms:divisions(table.factors[id].poly,bad,U)}))};
  const groups=w.retainedRecordGroups?w.retainedRecordGroups.map(s=>new Set(s)):[null],grades=[];
  for(const f of flags){
    const g=groups.map(s=>specialize(w,table,factors,f.p,f.u,s));grades.push({p:f.p,u:f.u,groups:g});
    if(g.every(s=>!s.possible))return {h:w.h,binomial:true,factors,grades,closed:true};
  }
  return {h:w.h,binomial:true,factors,grades,closed:false};
}
module.exports={forms,divisions,prove};
if(require.main===module){
  const fs=require('node:fs'),data=JSON.parse(fs.readFileSync(process.argv[2],'utf8')),w=data.qualifier||data;
  console.log(JSON.stringify(prove(w,require('./factors-'+w.model+'.json'),data.flags||w.fields)));
}
