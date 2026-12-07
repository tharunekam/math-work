import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { rankOneSegment } from "./rank_one_plane_cutoff.mjs";
import { conditionalTwin } from "./two_rank_plane_hybrid.mjs";
const file=name=>JSON.parse(readFileSync(new URL(name,import.meta.url),"utf8"));
const base=file("rank-one-plane-cutoff.json"),two=file("two-rank-plane-hybrid.json");
const cert=file("two-rank-unrestricted-height.json");
assert.equal(base.cutoff,cert.prime_cutoff);assert.equal(base.order_cutoff,cert.order_cutoff);
const table=denominatorTable(cert.order_cutoff,cert.totient_scan_through);
assert.deepEqual(table,cert.denominators_fourfold);
const maxDen4=Math.max(...table.flat().map(a=>a[0]));
const primeSupport=[2,3,5,7,11,13,17,19,23],prod=primeSupport.reduce((a,p)=>a*BigInt(p),1n);
const phi=primeSupport.reduce((a,p)=>a*BigInt(p-1),1n),maxDen=BigInt(maxDen4)/4n;
assert.equal(maxDen4%4,0);assert(prod*29n>2n*maxDen**2n);
assert(BigInt(cert.totient_scan_through)*phi>maxDen*prod);
const raw=rankOneSegment(two.cutoff,two.projection,two.weight_scale_bits,[],two.tail_assigned_to_second_from);
assert.equal(raw.count,two.primes);
const result=conditionalTwin(raw,4,table);assert.deepEqual(result,cert.result);
const height=BigInt(cert.coefficient_height),n=BigInt(result.guarantee),b=BigInt(cert.prime_cutoff);
assert(6n**(height-1n)<b**n && b**n<=6n**height);
console.log("One of the two unimodular forms needs",String(n),"distinct primes above",String(b),"and height at least",String(height));
function denominatorTable(lo,hi){
 const spf=new Uint32Array(hi+1);
 for(let p=2;p<=hi;p++)if(!spf[p]){spf[p]=p;if(p*p<=hi)for(let k=p*p;k<=hi;k+=p)if(!spf[k])spf[k]=p;}
 const out=Array.from({length:16},()=>[[Infinity,0],[Infinity,0]]);
 for(let e=lo+1;e<=hi;e++){let ones=0,tailOriginal=1,tailPhi=1;
   for(let n=e;n>1;){const p=spf[n];while(n%p===0)n/=p;
     if(p>=11){tailOriginal*=p;tailPhi*=p-1;}else{const idx=[2,3,5,7].indexOf(p);ones|=1<<idx;}}
   for(let m=0;m<16;m++){let d=e;for(let i=1;i<4;i++)if(m&ones&(1<<i)){const q=[2,3,5,7][i];d=d/q*(q-1);}
     let d4=4*d; if(m&ones&1)d4=3*d;
     for(const t of [0,1]){const effective=t?d4/tailOriginal*tailPhi:d4;
       if(!Number.isSafeInteger(effective))throw Error("inexact effective denominator");
       if(effective<out[m][t][0])out[m][t]=[effective,e];}
   }}
 return out;}
