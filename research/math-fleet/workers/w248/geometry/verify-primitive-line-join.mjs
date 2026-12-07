import fs from "node:fs";
import path from "node:path";
import crypto from "node:crypto";
import {gunzipSync} from "node:zlib";
import {fileURLToPath} from "node:url";
import assert from "node:assert/strict";

function halfBall(radius,visit){
 if(radius<0)return;
 visit(1,0,0,1,0);if(radius>=1)visit(0,-1,1,0,1);
 function grow(a,b,c,d,x,y){
  if(x+1<=radius){const q=b+a,t=d+c;
   visit(a,q,c,t,x+1);if(x+2<=radius)visit(q,-a,t,-c,x+2);
   grow(a,q,c,t,x+1,x+2);}
  if(y+1<=radius){const p=a+b,s=c+d;
   if(y+2<=radius)visit(p,b,s,d,y+2);visit(b,-p,d,-s,y+1);
   grow(p,b,s,d,y+2,y+1);}
 }
 grow(1,0,0,1,0,1);grow(0,-1,1,0,1,0);
}
function halfSize(q){let k=0;halfBall(q,()=>k++);return k;}
function joinLine(n,L,R,cutoff){
 const ra=Math.floor(cutoff/2),rb=cutoff-ra,num=halfSize(ra),A=new Int32Array(num),B=new Int32Array(num),next=new Int32Array(num),len=new Uint8Array(num),head=new Int32Array(n*n);head.fill(-1);
 const tab=new Uint8Array(n).fill(255),mod=x=>{const y=x%n;return y<0?y+n:y;};
 const LInv=[L[3],-L[1],-L[2],L[0]];let count=0,pairs=0;
 function normalized(M,a,b,c,d,fn){
    let C=mod(M[2]*a+M[3]*c),D=mod(M[2]*b+M[3]*d),aa=mod(M[0]*a+M[1]*c),bb=mod(M[0]*b+M[1]*d);
    const cc=mod(-C),dd=mod(-D);if(cc<C||cc===C&&dd<D){C=cc;D=dd;aa=mod(-aa);bb=mod(-bb);}
    fn(C*n+D,aa,bb);
 }
 halfBall(ra,(a,b,c,d,h)=>normalized(LInv,a,b,c,d,(key,aa,bb)=>{
   A[count]=aa;B[count]=bb;len[count]=h;next[count]=head[key];head[key]=count++;
 }));
 halfBall(rb,(a,b,c,d,h)=>normalized(R,a,b,c,d,(key,aa,bb)=>{
   for(let i=head[key];i!==-1;i=next[i]){pairs++;
    const k=mod(B[i]*aa-A[i]*bb),sum=len[i]+h;
    if(sum<tab[k])tab[k]=sum;
   }
 }));
 return {tab:Array.from(tab,v=>v===255?cutoff+1:v),halfball:count,pairs,cutoff};
}

function lineJobs(r){
 const labs=[null,...Array.from({length:2*r+1},(_,i)=>i-r)],step=i=>i===null?null:-i;const seen=new Set(),jobs=[];
 for(const i of labs)for(const j of labs){const orbit=[[i,j],[j,i],[step(i),step(j)],[step(j),step(i)]];
 if(orbit.some(x=>seen.has(JSON.stringify(x))))continue;for(const x of orbit)seen.add(JSON.stringify(x));jobs.push([i,j]);}
 return jobs;
}

function baselineQ(n){
 const md=x=>(x%n+n)%n,E=(a,b,c,d)=>((a*n+b)*n+c)*n+d,canon=(a,b,c,d)=>Math.min(E(md(a),md(b),md(c),md(d)),E(md(-a),md(-b),md(-c),md(-d)));
 const root=canon(1,0,0,1);const ages=new Map([[root,0]]),q=[root];for(let p=0;p<q.length;p++){let z=q[p],a0=z;const d=z%n;z=(z-d)/n;const c=z%n;z=(z-c)/n;const b=z%n,a=(z-b)/n,v=ages.get(a0)+1;
 for(const y of [canon(b,-a,d,-c),canon(a,b+a,c,d+c),canon(a,b-a,c,d-c)])if(!ages.has(y)){ages.set(y,v);q.push(y);}}
 return {ages,canon};
}

function lineProp(r,depth,lines){
 const {n,D,H,R,V,F}=r,m=x=>(x%n+n)%n;
 const enc=(a,b,c,d)=>(((a*n+b)*n+c)*n+d),dec=z=>{let d=z%n;z=Math.floor(z/n);let c=z%n;z=Math.floor(z/n);return [Math.floor(z/n),z%n,c,d]};
 const moves=([a,b,c,d])=>[[a,m(a+b),c,m(c+d)],[a,m(b-a),c,m(d-c)],[b,m(-a),d,m(-c)],[m(-b),a,m(-d),c],[m(a+c),m(b+d),c,d],[m(a-c),m(b-d),c,d],[m(-c),m(-d),a,b],[c,d,m(-a),m(-b)]];
 const seeds=Array.from({length:depth+1},()=>new Set);
 function seed(v,h){const j=D-h;if(j<0)throw Error("bad length");if(j<=depth)seeds[j].add(enc(...v.map(m)));}
 for(let k=0;k<n;k++){
   seed([1,k,0,1],R[k]);seed([-1,-k,0,-1],1+V[k]);
   for(const e of [-1,1]){seed([0,-e,e,e*k],V[k]);seed([e*k,-e,e,0],V[k]);}
 }
 const exact=seeds.map(a=>new Set(a));
 function add(v,h,flat){const j=D-h,key=enc(...v.map(m));if(j<0)throw Error("D bound");if(j<=depth){seeds[j].add(key);if(!flat)exact[j].add(key);}}
 for(const [i,j,M,v] of lines){
  const A=i===null?[1,0,0,1]:[i,-1,1,0],B=j===null?[1,0,0,1]:[0,1,-1,j];
  for(let k=0;k<n;k++){
   const [a0,c0]=[A[0],A[2]],b0=A[1]+a0*k,d0=A[3]+c0*k;
   const a=m(a0*B[0]+b0*B[2]),b=m(a0*B[1]+b0*B[3]),c=m(c0*B[0]+d0*B[2]),d=m(c0*B[1]+d0*B[3]);
   if(c===0&&a===d&&(a===1||a===n-1))continue;
   for(const e of [-1,1])for(const sign of [-1,1]){add([e*a,e*sign*b,e*sign*c,e*d],v[k],v[k]>M);add([e*d,-e*sign*b,-e*sign*c,e*a],v[k],v[k]>M);}
  }
 }
 const Z=F.map(x=>enc(...x));const T=new Set(Z);for(const z of seeds[0])if(!T.has(z))throw Error("terminal mismatch");
 const known=[T],stats=[];for(let j=1;j<=depth;j++){
   const U=new Set(seeds[j]);
   for(const z of known[j-1]){if(n%2)U.add(z);for(const x of moves(dec(z)))U.add(enc(...x));}
   known.push(U);let block=0;for(let i=0;i<j;i++)if(n%2||i%2===j%2)block+=H[D-i];
   const bound=Math.max(exact[j].size,U.size-block);if(bound>H[D-j])throw Error("bad "+[n,j,bound,H[D-j]]);
   stats.push({step:j,locations:U.size,explicit:exact[j].size,bound,deeper:H[D-j+1],actual:H[D-j]});
 }
 return {n,stats};
}


const here=path.dirname(fileURLToPath(import.meta.url));
const full=JSON.parse(fs.readFileSync(path.join(here,"parabolic-propagation-results.json"),"utf8"));
const manifest=JSON.parse(fs.readFileSync(path.join(here,"primitive-line-join-results.json"),"utf8"));
const input=process.argv[2]??path.resolve(here,"../enumeration/row-fiber");
function axes(i,j){
 return [i===null?[1,0,0,1]:[i,-1,1,0],j===null?[1,0,0,1]:[0,1,-1,j]];
}
function chart(n,k,A,B,canon){
 const a=A[0],b=A[1]+k*A[0],c=A[2],d=A[3]+k*A[2];
 return canon(a*B[0]+b*B[2],a*B[1]+b*B[3],c*B[0]+d*B[2],c*B[1]+d*B[3]);
}
let tests=0;
for(const [n,size,diameter,count] of manifest.native_js_small_reference_rows){
 const {ages,canon}=baselineQ(n);assert.equal(ages.size,size);assert.equal(Math.max(...ages.values()),diameter);
 let checks=0;
 for(const [i,j] of lineJobs(2)){
  const [A,B]=axes(i,j),d=diameter-diameter%2,query=joinLine(n,A,B,d);
  for(let k=0;k<n;k++){const key=chart(n,k,A,B,canon);assert.equal(query.tab[k],Math.min(d+1,ages.get(key)));checks++;}
 }
 assert.equal(count,checks);tests+=checks;
}
assert.equal(8177,tests);
const large=new Map(manifest.certificates.map(c=>[c.n,c]));let num=0,joins=0,fourth=0;
for(const [file,sha] of Object.entries(full.inputs)){
 const envelope=JSON.parse(fs.readFileSync(path.join(input,file),"utf8"));
 const raw=gunzipSync(Buffer.from(envelope.gzip_base64,"base64"));assert.equal(crypto.createHash("sha256").update(raw).digest("hex"),sha);
 for(const line of raw.toString("utf8").trimEnd().split("\n")){
  const a=JSON.parse(line),n=a.n,H=a.signed,D=H.length-1;const r={n,H,D,R:a.translation_distances,V:a.rotated_translation_distances,F:a.terminal},c=large.get(n);
  assert.equal(n,1025+num);num++;
  const queries=c?c.choices.map(([i,j,M])=>{
   const [A,B]=axes(i,j),v=joinLine(n,A,B,M);
   assert(v.tab.length===n);joins++;return [i,j,M,v.tab];
  }):[];
  const result=lineProp(r,4,queries);
  if(c){const s=result.stats[c.step-1];assert.equal(s.bound,c.bound);assert.equal(s.deeper,c.deeper);assert.equal(s.actual,c.actual);assert(s.bound>=s.deeper);}
  const fourthRank=result.stats[3];assert(fourthRank.bound>=fourthRank.deeper);fourth++;
 }
}
assert.equal(num,176);assert.equal(fourth,176);
console.log(JSON.stringify({small_exact_comparisons:tests,large_moduli:num,additional_line_joins:joins,fourth:fourth}));
