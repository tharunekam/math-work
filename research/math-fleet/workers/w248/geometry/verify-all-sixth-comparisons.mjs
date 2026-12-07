import fs from "node:fs";
import path from "node:path";
import crypto from "node:crypto";
import {fileURLToPath} from "node:url";
import {gunzipSync} from "node:zlib";
import assert from "node:assert/strict";
import {joinLine} from "./primitive-line-kernel.mjs";
import {sixth} from "./borel-chart-kernel.mjs";
function directionPairs(max){
 const md=(v)=>v[2]<0||v[2]===0&&v[0]<0?v.map(x=>-x):v;
 const dirs=[{A:[1,0,0,1],depth:0}],seen=new Set(["1,0"]);
 for(let k=0;k<dirs.length;k++){const {A:[a,b,c,d],depth}=dirs[k];if(depth===max)continue;
  for(const M of [[-c,-d,a,b],[a+c,b+d,c,d],[a-c,b-d,c,d]]){
   const A=md(M),key=A[0]+","+A[2];if(seen.has(key))continue;seen.add(key);dirs.push({A,depth:depth+1});
  }}
 const index=new Map(dirs.map(({A},i)=>[A[0]+","+A[2],i]));const reflect=dirs.map(({A:[a,b,c,d]},i)=>c===0?i:index.get((-a)+","+c));
 const ids=new Set(),jobs=[];for(let l=0;l<dirs.length;l++)for(let r=0;r<dirs.length;r++){
 const orbit=[[l,r],[r,l],[reflect[l],reflect[r]],[reflect[r],reflect[l]]];if(orbit.some(p=>ids.has(p+"")))continue;for(const p of orbit)ids.add(p+"");
 const left=dirs[l],right=dirs[r];jobs.push({A:left.A,B:right.A,order:Math.max(left.depth,right.depth),sum:left.depth+right.depth});}
 jobs.sort((a,b)=>a.order-b.order||a.sum-b.sum);return {dirs,jobs};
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
 function add(v,h,flat){v=v.map(m);if(flat&&n%2===0){const [a,b,c,d]=v,odd=(a+d)%2===0&&(a%2!==1||b%2!==0||c%2!==0||d%2!==1);if((h%2===1)!==odd)h++;}const j=D-h,key=enc(...v);if(j<0)throw Error("D bound");if(j<=depth){seeds[j].add(key);if(!flat)exact[j].add(key);}}
 for(const [i,j,M,v] of lines){
  const A=i,B=[j[3],-j[1],-j[2],j[0]];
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
const source=path.resolve(here,"../enumeration/row-fiber");
const map=JSON.parse(fs.readFileSync(path.join(here,"borel-census/all-176-sixth.json"),"utf8"));
const keys=JSON.parse(fs.readFileSync(path.join(here,"parabolic-propagation-results.json"),"utf8")).inputs;
const chosen=process.argv[2]===undefined?null:Number(process.argv[2]);
let levels=0,totalJoins=0,totalCharts=0;
for(const [file,sha] of Object.entries(keys)){
 const packet=JSON.parse(fs.readFileSync(path.join(source,file),"utf8"));
 if(chosen!==null&&!packet.levels.includes(chosen))continue;
 const raw=gunzipSync(Buffer.from(packet.gzip_base64,"base64"));
 assert.equal(crypto.createHash("sha256").update(raw).digest("hex"),sha);
 for(const line of raw.toString().trimEnd().split("\n")){
  const a=JSON.parse(line),n=a.n;
  if(chosen!==null&&chosen!==n)continue;
  const [N,method,ref,queries,lower,largerRadius,actual]=map.rows[n-1025];
  assert.equal(n,N);
  const H=a.signed,D=H.length-1,M=D-6;
  assert.equal(H[D-5],largerRadius);assert.equal(H[M],actual);
  const r={n,D,H,R:a.translation_distances,V:a.rotated_translation_distances,F:a.terminal};
  const record=JSON.parse(fs.readFileSync(path.join(here,"borel-census",ref),"utf8")).rows;
  if(method==="borel"){
   const raw=record.find(s=>s.n===n),q=sixth(n,D,largerRadius,undefined,ref.startsWith("finite-orbit"));
   assert.deepEqual(JSON.parse(JSON.stringify(q.charts)),raw.charts);assert.equal(q.pure,raw.pure??0);
   assert.equal(q.sum,lower);assert.equal(q.charts.length,queries);totalCharts+=queries;
  }else{
   let lines=[];
   if(method==="fixed"){
    assert.deepEqual(record.find(s=>s[0]===n),[n,queries,lower,largerRadius,actual]);
    const jobs=directionPairs(3).jobs.filter(({A,B})=>!(A[2]===0&&(B[2]===0||B[0]===0)));
    for(const {A,B} of jobs.slice(0,queries)){
     const inv=[B[3],-B[1],-B[2],B[0]];
     lines.push([A,B,M,joinLine(n,A,inv,M).tab]);totalJoins++;
    }
   }else{
    assert.equal(method,"base");assert.equal(queries,0);
    assert.deepEqual(record.find(s=>s[0]===n),[n,D,lower,largerRadius,actual]);
   }
   const q=lineProp(r,6,lines).stats[5];assert.equal(q.bound,lower);
  }
  assert(lower>=largerRadius&&lower<=actual);levels++;
 }
}
assert.equal(levels,chosen===null?176:1);
console.log(JSON.stringify({levels,totalJoins,totalCharts,allSixthComparisons:true}));
