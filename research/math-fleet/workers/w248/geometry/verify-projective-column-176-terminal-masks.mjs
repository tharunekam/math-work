import fs from "node:fs";
import path from "node:path";
import {fileURLToPath} from "node:url";
import crypto from "node:crypto";
import {gunzipSync} from "node:zlib";
import assert from "node:assert/strict";
function forbiddenCrossRatios(){
 const patterns=[],I=[1,0],v=a=>[a,1];
 for(let a=1;a<=2;a++)for(let b=1;b<=2;b++)for(let c=1;c<=2;c++)patterns.push([v(0),v(a),v(a+b),v(a+b+c)]);
 for(const d of [I,[1,2],[-1,2],[1,3],[-1,3]])patterns.push([v(-1),v(0),v(1),d]);
 const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a),det=(x,y)=>x[0]*y[1]-x[1]*y[0];const ratios=new Set,perPattern=[];
 for(const A of patterns){const orbit=new Set;
 for(let i=0;i<4;i++)for(let j=0;j<4;j++)if(j!==i)for(let k=0;k<4;k++)if(k!==i&&k!==j){
  const l=6-i-j-k,up=det(A[i],A[k])*det(A[j],A[l]),down=det(A[i],A[l])*det(A[j],A[k]),g=gcd(up,down)*Math.sign(down);
  const key=up/g+"/"+(down/g);ratios.add(key);orbit.add(key);
 }perPattern.push([...orbit].sort());}
 return {patterns,ratios:[...ratios].sort(),perPattern};
}
const fr=forbiddenCrossRatios().ratios;
function marks(n,F){
 let factors=[];for(let p=2;p<=n;p++)if(n%p===0){let prime=true;for(let t=2;t*t<=p;t++)if(p%t===0){prime=false;break;}if(prime)factors.push(p);}
 let choices=[];for(const p of factors){
  const mod=x=>(x%p+p)%p,inv=new Int32Array(p);inv[1]=1;for(let j=2;j<p;j++)inv[j]=mod(-Math.floor(p/j)*inv[p%j]);
  const C=new Set(fr.map(s=>{const [a,b]=s.split("/").map(Number);return mod(a)*inv[b%p]%p;}));
  const A=[...new Set(F.map(row=>{const b=mod(row[1]),d=mod(row[3]);return d?b*inv[d]%p:p;}))].sort((a,b)=>a-b);
  const method=A.length<=Math.min(3,Math.floor((p+1)/2))?"width":null;
  if(method){choices.push([p,method,A]);continue;}
  if(p<7)continue;
  const v=z=>z===p?[1,0]:[z,1],det=(a,b)=>mod(a[0]*b[1]-a[1]*b[0]);let okay=true;
  for(let a=0;a<A.length&&okay;a++)for(let b=0;b<a&&okay;b++)for(let c=0;c<b&&okay;c++)for(let d=0;d<c&&okay;d++){
   const [x,y,z,t]=[a,b,c,d].map(j=>v(A[j])),num=det(x,z)*det(y,t)%p,den=det(x,t)*det(y,z)%p;
   if(C.has(num*inv[den]%p))okay=false;
  }
  if(okay)choices.push([p,"code",A]);
 }return choices;
}
const here=path.dirname(fileURLToPath(import.meta.url)),indices=JSON.parse(fs.readFileSync(path.join(here,"parabolic-propagation-results.json"),"utf8")).inputs;
const evidence=JSON.parse(fs.readFileSync(path.join(here,"projective-column-176-terminal-masks.json"),"utf8")).rows;
let solved=0,odd=0,levels=0;
for(const [file,digest] of Object.entries(indices)){
 const record=JSON.parse(fs.readFileSync(path.join(here,"../enumeration/row-fiber",file),"utf8"));
 const raw=gunzipSync(Buffer.from(record.gzip_base64,"base64"));assert.equal(crypto.createHash("sha256").update(raw).digest("hex"),digest);
 for(const l of raw.toString().trimEnd().split("\n")){
  const row=JSON.parse(l),q=marks(row.n,row.terminal);assert.deepEqual([row.n,row.terminal.length,q],evidence[row.n-1025]);
  if(q.length){solved++;odd+=row.n%2;}levels++;
 }
}
assert.deepEqual([levels,solved,odd],[176,142,66]);
console.log(JSON.stringify({levels,solved,odd}));