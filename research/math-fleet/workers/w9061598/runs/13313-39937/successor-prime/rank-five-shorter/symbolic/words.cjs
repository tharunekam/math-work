"use strict";
const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict");
const {collectRows}=require("../directed.cjs"),{first,after}=require("../extend.cjs");
const read=f=>JSON.parse(fs.readFileSync(path.join(__dirname,f),"utf8"));
function reconstruct(){
 const original=collectRows(),rows=[];
 for(const len of [14,15,16,17]){
  for(let i=0;i<original[len].length;i+=128)for(const z of read("../length-"+len+"/next-"+String(i).padStart(4,"0")+".json").records){
   if(z.forms.length)rows.push({origin:[len,z.i],suffix:[],names:original[len][z.i].map(String),cut:z.cut,forms:z.forms});
  }
 }
 for(const len of [14,15,16]){
  let input=first(original,len);
  for(let stage=2;stage<=18-len;stage++){
   const records=[];
   for(let i=0;i<input.length;i+=64)records.push(...read("../level-"+stage+"-"+len+"/range-"+String(i).padStart(4,"0")+".json").records);
   for(const z of records)if(z.forms?.length)rows.push({origin:z.origin,suffix:z.suffix,names:z.row,cut:z.cut,forms:z.forms});
   input=after(records);
  }
 }
 const lower=(2n**52n-13313n)/39936n+1n,already=read("../../rank-six-shorter/paired/progression-product/sibling-16-256-complete.json").partitions.filter(z=>z.kind==="all-progression-product").map(z=>[BigInt(z.firstK),BigInt(z.lastK)]);
 function remove([a,b],[l,u]){if(b<l||u<a)return [[a,b]];const out=[];if(a<l)out.push([a,l-1n]);if(u<b)out.push([u+1n,b]);return out;}
 for(const row of rows)row.forms=row.forms.map(f=>{const a=BigInt(f.firstK)>lower?BigInt(f.firstK):lower,b=BigInt(f.lastK);let bounds=a>b?[]:[[a,b]];for(const h of already)bounds=bounds.flatMap(r=>remove(r,h));return {j:f.j,ranges:bounds.map(r=>r.map(String))};}).filter(e=>e.ranges.length);
 return rows;
}
function symbolicWords(rows){const N=1n<<64n,mask=N-1n,C=(2n**3328n+1n)/((2n**256n+1n)*13313n*39937n),bases=[1238926361552897n,93461639715357977769163558199606896584051237541638188580280321n],words=new Set();for(const [n,b]of bases.entries()){let x=b%(4n*N);for(let k=0;;k++){if(k>=[3,9][n])words.add((N-(x+3n)/4n)&mask);if(x===1n)break;x=x*x%(4n*N)}}const cache=new Map(),nu=x=>{let i=0;while(!(x&1n)){x>>=1n;i++}return i},inv=x=>{let t=1n;for(let j=0;j<6;j++)t=t*(2n-x*t)&mask;if((t*x&mask)!==1n)throw Error('not inverted');return t};function bucket(j){let v=cache.get(j);if(v)return v;const m=(1n<<BigInt(10+nu(j)))-1n,lookup=new Map();for(const w of words){const k=Number(w&m);if(!lookup.has(k))lookup.set(k,[]);lookup.get(k).push(w)}v={m,lookup};cache.set(j,v);return v}const summary={rowCount:rows.length,words:words.size,forms:0,intervals:0,subsets:0,fixedWordHits:[],lowBitCompatible:0,fullResidueLifts:0,progressionTests:0,divisors:[],maximumCap:0,attaining:null};for(let i=0;i<rows.length;i++){const row=rows[i],ns=row.names.map(BigInt);let tips=[31n,223n,607n],weight=[3n,5n,7n,19n,31n,223n,607n,...ns].reduce((v,x)=>v+nu(x+1n),0);for(const q of ns)tips=[...tips.filter(t=>(q+1n)%t!==0n),q];const pp=[1n];for(const t of tips){const n=pp.length;for(let k=0;k<n;k++)pp.push(pp[k]*t&mask)}for(let k=0;k<pp.length;k++)if(words.has(pp[k]))summary.fixedWordHits.push({i,k});const cut=BigInt(row.cut);for(const z of row.forms){summary.forms++;summary.intervals+=z.ranges.length;summary.subsets+=pp.length;const j=BigInt(z.j),rr=z.ranges.map(([a,b])=>[BigInt(a),BigInt(b)]),{m,lookup}=bucket(j),q0=j*13313n-1n;const cap=weight+nu(j)+5+9+2*63+438+490+1508;if(cap>summary.maximumCap){summary.maximumCap=cap;summary.attaining={i,j:z.j}}for(const [k,P]of pp.entries()){const candidates=lookup.get(Number(q0*P&m));if(!candidates)continue;const inverse=inv(P);for(const word of candidates){summary.lowBitCompatible++;const w=word*inverse&mask;for(let q=w;q<cut;q+=N){if(q<2n**56n)continue;summary.fullResidueLifts++;if((q+1n)%j)continue;const r=(q+1n)/j;if(r%39936n!==13313n)continue;const index=(r-13313n)/39936n;if(!rr.some(([l,u])=>l<=index&&index<=u))continue;if((P*q&mask)!==word)throw Error('false word');summary.progressionTests++;if(C%r===0n)summary.divisors.push({i,k,j:z.j,q:String(q),r:String(r)})}}}}}return summary}
module.exports={reconstruct,symbolicWords};
if(require.main===module){
 const profiles=reconstruct(),r=read("word-results.json");
 assert.deepEqual(profiles,read("profiles.json"));
 assert.deepEqual(symbolicWords(profiles.filter(z=>z.names.length===17)),r.at18);
 assert.deepEqual(symbolicWords(profiles.filter(z=>z.names.length===16)),r.at17);
 console.log(r.at18.rowCount,r.at18.forms,r.at18.progressionTests,r.at18.divisors.length,r.at18.maximumCap);
}
