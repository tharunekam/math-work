import fs from "node:fs";import path from "node:path";import {fileURLToPath} from "node:url";import {gunzipSync} from "node:zlib";import crypto from "node:crypto";import assert from "node:assert/strict";
function group(p) {
 const mod=x=>(x%p+p)%p,inv=Array(p).fill(0);inv[1]=1;for(let k=2;k<p;k++)inv[k]=(p-Math.floor(p/k)*inv[p%k]%p)%p;
 const enc=(a,b,c,d)=>((a*p+b)*p+c)*p+d,canon=(a,b,c,d)=>Math.min(enc(mod(a),mod(b),mod(c),mod(d)),enc(mod(-a),mod(-b),mod(-c),mod(-d)));
 const I=canon(1,0,0,1),queue=[I],map=new Map([[I,0]]),N=[],values=[];
 for(let i=0;i<queue.length;i++){
  let x=queue[i];const d=x%p;x=(x-d)/p;const c=x%p;x=(x-c)/p;const b=x%p,a=(x-b)/p;values.push(d?b*inv[d]%p:p);
  const z=[canon(a,a+b,c,c+d),canon(a,b-a,c,d-c),canon(b,-a,d,-c)];N.push(z.map(y=>{if(!map.has(y)){map.set(y,queue.length);queue.push(y);}return map.get(y);}));
 }
 const cycles=[],seen=new Uint8Array(N.length);
 for(let i=0;i<N.length;i++)if(!seen[i]){const cyc=[];let x=i;do{seen[x]=1;cyc.push(x);x=N[x][0];}while(x!==i);cycles.push(cyc);}
 return {p,N,values,cycles,queue};
}

function cylinder(p,u,A){
 const g=group(p),inv=Array(p).fill(0);inv[1]=1;for(let k=2;k<p;k++)inv[k]=(p-Math.floor(p/k)*inv[p%k]%p)%p;
 const result=[];for(let z of g.queue){const d=z%p;z=(z-d)/p;const c=z%p;z=(z-c)/p;const b=z%p,a=(z-b)/p,den=(c*u+d)%p,val=den?(a*u+b)%p*inv[den]%p:p;if(A.includes(val))result.push([a,b,c,d]);}
 return result;
}
const d=path.dirname(fileURLToPath(import.meta.url)),all=JSON.parse(fs.readFileSync(path.join(d,"closed-projective-cylinder-assignments.json"),"utf8"));
for(const [n,j,p,u,A,count,labels] of all){
 const f=JSON.parse(fs.readFileSync(path.join(d,"../enumeration/row-fiber","upper-"+n+".json"),"utf8")),raw=gunzipSync(Buffer.from(f.gzip_base64,"base64"));
 assert.equal(crypto.createHash("sha256").update(raw).digest("hex"),f.sha256);
 const actual=JSON.parse(raw).selected.filter(a=>a[0]>=j).map(z=>z.slice(1)),X=cylinder(p,u,A),map=new Map(labels),mod=v=>(v%p+p)%p;
 const key=v=>v.reduce((t,w)=>p*t+mod(w),0),canon=v=>Math.min(key(v),key(v.map(t=>-t))),used=new Set;
 assert.equal(map.size,count);assert.equal(X.length,count);for(const a of actual)assert(map.has(canon(a)));
 for(const [a,b,c,d] of X){const marks=[[a,b,c,d],[a,a+b,c,c+d],[a,b-a,c,d-c],[b,-a,d,-c]];
  const out=map.get(canon(marks[0]));assert.equal(out.length,2);
  for(const i of out){const y=canon(marks[i]);assert(!used.has(y));used.add(y);}
 }
 assert.equal(used.size,2*count);console.log(JSON.stringify({n,j,fullCyl:count,physical:actual.length,distinct:used.size}));
}
