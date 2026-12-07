/** Compare the two target capacities through the pinned seven-level physical fallback. */
import {execFileSync} from "node:child_process";
import {createHash} from "node:crypto";
import {readFileSync} from "node:fs";
import {generateRank} from "../../reproduce.mjs";
import {incremental} from "../../diagnostic/incremental.mjs";
import {parityBits} from "../../diagnostic/physical-capacities.mjs";
const revision="00c0888b5980a60f19397b17b84d2e3edb653850";
const path="research/math-fleet/workers/w382/native/portable21/row-search/verify.mjs";
const source=process.env.H2_ROW_SOURCE?readFileSync(process.env.H2_ROW_SOURCE):execFileSync("git",["show",revision+":"+path]);
if(createHash("sha256").update(source).digest("hex")!=="630a18a688c46aad5c9129b15fa05eddf0caa6971b34d7defd8b8996248b85fe")throw Error("Wrong physical cutoff source");
const {referenceTables,capacities20,cap23}=await import("data:text/javascript;base64,"+source.toString("base64"));
function generatedCapacity(n) {
 const size=2**n, top=(1n<<BigInt(size))-1n, columns=[];
 for(let j=0;j<n;j++){
   let pos=2**j, c=((1n<<BigInt(pos))-1n)<<BigInt(pos);
   for(let w=2*pos;w<size;w*=2)c|=c<<BigInt(w);
   columns.push(c);
 }
 let blocked=0n;
 for(let d=1;3*d<n;d++)for(let a=0;a+3*d<n;a++)
   blocked|=columns[a]&columns[a+d]&columns[a+2*d]&columns[a+3*d];
 const free=top^blocked, counts=[];
 for(let j=0;j<n;j++){
   let carry=columns[j];
   for(let i=0;carry!==0n;i++){
     const old=counts[i]??0n;counts[i]=old^carry;carry&=old;
   }
 }
 const threshold=[],exactBits=[0n,0n,0n,0n],histogram=[],written=[0n,0n,0n,0n];
 let previous=top;
 for(let k=0;k<=15;k++){
   let truth=free;
   for(let i=0;i<counts.length;i++)truth&=((k>>>i)&1)?counts[i]:(top^counts[i]);
   for(let i=0;i<n;i++)truth|=(truth<<BigInt(2**i))&columns[i];
   threshold.push(truth);
   if(k&&k<=14)for(let b=0;b<4;b++)written[b]=((k>>>b)&1)?written[b]|truth:written[b]^(written[b]&truth);
   if(k){
     const cap=previous^truth;
     if((truth&previous)!==truth)throw Error("Broken threshold nesting");
     for(let i=0;i<4;i++)if(((k-1)>>>i)&1)exactBits[i]|=cap;
   }
   previous=truth;
 }
 if(previous!==0n||threshold[0]!==top)throw Error("Capacity range mismatch");
 for(let b=0;b<4;b++)if(written[b]!==exactBits[b])throw Error("Inconsistent written plane");
 const pages=[];
 function split(depth,p){
   if(!depth){pages.push(p);return;}
   const stride=BigInt(1024*2**(depth-1)),mask=(1n<<stride)-1n;
   split(depth-1,p.map(x=>x&mask));split(depth-1,p.map(x=>x>>stride));
 }
 split(13,written);
 if(pages.length!==8192)throw Error("Physical page coverage");
 const raws=pages.map(p=>p.map(v=>v.toString(16).padStart(256,'0')));
 const octets=exactBits.map(w=>w.toString(16).padStart(size/4,"0"));
 const capacity=new Uint8Array(size);
 for(let q=0;q<size/4;q++){
   const ds=octets.map(s=>parseInt(s[s.length-1-q],16));
   const paged=raws[q>>>8].map(s=>parseInt(s[255-(q&255)],16));
   if(ds.some((v,b)=>v!==paged[b]))throw Error("Physical page transposition at "+q);
   for(let b=0;b<4;b++){
     const a=((ds[0]>>>b)&1)|(((ds[1]>>>b)&1)<<1)|(((ds[2]>>>b)&1)<<2)|(((ds[3]>>>b)&1)<<3);
     capacity[4*q+b]=a;histogram[a]=(histogram[a]??0)+1;
   }
 }
 return {capacity,histogram};
}
const start=Date.now(),generated=generatedCapacity(23),construction_ms=Date.now()-start;
const original=cap23(),histogram=generated.histogram;
for(let i=0;i<original.length;i++)if(original[i]!==generated.capacity[i])throw Error("Physical capacity mismatch at "+i);
const words=[];for(let k=14;k>=9;k--)generateRank(k,words);
const t=Date.now();
const right=incremental(words,12,(a,b)=>generated.capacity[a]+generated.capacity[b]<=18);
if(right.fails||right.nodes!==6355845)throw Error("Wrong physical H2 result");
console.log(JSON.stringify({width:23,whole_domain:original.length,disagreements:0,histogram,construction_ms,right,right_ms:Date.now()-t},null,2));
