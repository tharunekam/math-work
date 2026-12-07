import fs from "node:fs";import path from "node:path";import {createHash} from "node:crypto";import {make} from "./emit.mjs";
function best(m){ const factorsPhi=new Map();function cyclotomic(n) {
  if(factorsPhi.has(n))return factorsPhi.get(n);
  let v=Array(n+1).fill(0n);v[n]=1n;v[0]=-1n;
  for(let j=1;j<n;j++)if(n%j===0){let div=cyclotomic(j),out=Array(v.length-div.length+1).fill(0n);
   for(let i=out.length-1;i>=0;i--){out[i]=v[i+div.length-1];for(let k=0;k<div.length;k++)v[i+k]-=out[i]*div[k];}
   if(v.some(a=>a!==0n))throw Error("cyclotomic polynomial division failed");v=out;}
  factorsPhi.set(n,v);return v;
 }
 const M=cyclotomic(m),d=M.length-1,zero=Array(d).fill(0n);
 const K=(x=[])=>{let a=Array(Math.max(d,x.length)).fill(0n);x.forEach((b,i)=>a[i]=BigInt(b));for(let i=a.length-1;i>=d;i--){let b=a[i];for(let j=0;j<d;j++)a[i-d+j]-=b*M[j];}return a.slice(0,d);};
 const add=(a,b)=>a.map((x,i)=>x+b[i]),sub=(a,b)=>a.map((x,i)=>x-b[i]),scale=(a,n)=>a.map(z=>z*BigInt(n));
 const nonzero=a=>a.some(x=>x!==0n),one=K([1]),z=K([0,1]);
 const mult=(a,b)=>{let p=Array(2*d-1).fill(0n);for(let i=0;i<d;i++)if(a[i])for(let j=0;j<d;j++)if(b[j])p[i+j]+=a[i]*b[j];return K(p);};
 const zz=[one];for(let i=1;i<m;i++)zz.push(mult(zz[i-1],z));const Z=i=>zz[(i%m+m)%m];
 const key=a=>a.join(",");
 const labels=[];for(let e=1;e<=Math.floor(m/2);e++)labels.push(sub(sub(scale(one,2),Z(e)),Z(-e)));

 const ans=[0];for(let a=0;a<m;a++)for(let b=0;b<m;b++){const x=sub(add(one,Z(a)),Z(b)),y=sub(add(one,Z(-a)),Z(-b));if(!nonzero(x)||!nonzero(sub(mult(x,y),one)))continue;const hits=zz.map((u,i)=>labels.findIndex(l=>!nonzero(sub(mult(sub(x,u),sub(y,Z(-i))),l))));const n=hits.filter(k=>k>=0).length;if(n>ans[0])ans.splice(0,ans.length,n,a,b,hits);}
 return ans;}
const manifest=JSON.parse(fs.readFileSync(new URL("models.json",import.meta.url),"utf8")),output=process.argv[2];const sha=x=>createHash("sha256").update(x).digest("hex");if(output)fs.mkdirSync(output,{recursive:true});if(sha(fs.readFileSync(new URL("ExplicitOldSpoke.lean",import.meta.url)))!==manifest.common_sha256||sha(fs.readFileSync(new URL("emit.mjs",import.meta.url)))!==manifest.emitter_sha256)throw Error("common source changed");
for(const q of manifest.models){const r=best(q.m),pairs=r[3].flatMap((j,i)=>j<0?[]:[[i,j+1]]);if(JSON.stringify([q.old_hits,q.a,q.b,q.pairs])!==JSON.stringify([r[0],r[1],r[2],pairs]))throw Error("independent cyclotomic coordinates changed");const src=make(q.m,q.a,q.b,q.pairs);if(sha(src)!==q.source_sha256)throw Error("stock proof source changed");if(output)fs.writeFileSync(path.join(output,"Extremizer"+q.m+".lean"),src);console.log(q.m,q.a,q.b,q.old_hits,sha(src));}
