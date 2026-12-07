/** Compare exact and partition capacities, verify positive and monotone bitplane witnesses,
 * then replay the H2 fibres using the chosen physical cutoff and interval decompositions. */
import {physicalCapacities,contiguousBounds,partitionBounds,parityBits} from "./physical-capacities.mjs";
import {generateRank} from "../reproduce.mjs";
import {incremental} from "./incremental.mjs";
function monotoneCheck(physical,width){const n=width-1,N=2**n,domain=(1n<<BigInt(N))-1n;
function pack(chunks){let s="";for(let i=chunks.length-1;i>=0;i--)s+=chunks[i].toString(16).padStart(8,"0");return BigInt("0x"+s);}
const cols=[];for(let j=0;j<n;j++){let stride=2**j,z=((1n<<BigInt(stride))-1n)<<BigInt(stride);for(let k=j+1;k<n;k++)z|=z<<BigInt(2**k);cols.push(z);}
const output=[];for(let b=0;b<4;b++){const small=new Uint32Array(N/32);for(let mask=0;mask<N;mask++)if(physical[2*mask+1]&(1<<b))small[mask>>>5]|=1<<(mask&31);output.push(pack(small));}
function compare(x,y,c){for(let i=0;i<Math.max(x.length,y.length);i++){const a=x[i]??0n,b=y[i]??0n,d=a^b;c=(c^(c&d))|(b&d);}return c;}
function inc(c,x){if(!x.length)return [c];return[x[0]^c,...inc(c&x[0],x.slice(1))];}
for(let j=0;j<n;j++){const mask=domain^cols[j],lower=output.map(r=>{const off=r&mask;return off|(off<<BigInt(2**j));});if(compare(lower,output,domain)!==domain)throw Error("Monotonicity failure");}
let populations=[];for(const c of cols)populations=inc(c,populations);let ap=0;
for(const occupied of [false,true]){const phys=[occupied?domain:0n,...cols];let blocked=0n;ap=0;for(let d=1;3*d<width;d++)for(let a=0;a+3*d<width;a++){blocked|=phys[a]&phys[a+d]&phys[a+2*d]&phys[a+3*d];ap++;}const fixed=occupied?inc(domain,populations):populations;if((blocked|compare(fixed,output,domain))!==domain)throw Error("Free bound failure");}
return {width,interior_bits:n,domain_words:N,monotonicity_predicates:n,monotonicity_entries:n*N,free_masks_two_conditions:2*N,physical_progressions:ap};}
const block=Number(process.argv[2]??23),cuts=process.argv[3]??"all";
if(![12,20,21,22,23].includes(block)||!["original","both","parity","all"].includes(cuts))throw Error("Invalid cutoff or cuts");
const capacity=physicalCapacities(),stats=[];
for(const n of [22,23]){
  const original=partitionBounds(capacity,n),gap=Array(4).fill(0);
  for(let w=0;w<original.length;w++)gap[original[w]-capacity[w]]++;
  stats.push({width:n,gaps:gap,checked:monotoneCheck(capacity,n)});
}
const low=block===12?partitionBounds(capacity,22):contiguousBounds(capacity,22,block);
const high=block===12?partitionBounds(capacity,23):contiguousBounds(capacity,23,block);
let straight=0,other=0,parity=0;
function closing(n,f) {
  if(low[n]+high[f]<=18){straight++;return true;}
  if((cuts==="both"||cuts==="all")&&high[n+((f&1)<<22)]+low[f>>>1]<=18){other++;return true;}
  if((cuts==="parity"||cuts==="all")&&high[parityBits(n)+(parityBits(f)<<11)]+low[parityBits(n>>>1)+(parityBits(f>>>1)<<11)]<=18){parity++;return true;}
  return false;
}
const words=[];
for(let k=14;k>=9;k--)generateRank(k,words);
const t=Date.now(),right=incremental(words,12,closing);
if(right.fails)throw Error("Unresolved physical continuation");
console.log(JSON.stringify({block,cuts,stats,right,straight,other,parity,ms:Date.now()-t},null,2));
