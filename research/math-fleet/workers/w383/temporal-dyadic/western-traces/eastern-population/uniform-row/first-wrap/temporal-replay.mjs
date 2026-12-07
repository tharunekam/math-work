// Independent replay using 32 time steps per word. XOR prefix sums integrate
// each column's Boolean driver. Memory is independent of the maximum time.
import assert from 'node:assert/strict';
function temporal(maxM, K=42, period=33554432, residues=[0,4,6291460,8388612,16777216,16777220,23068676,25165824]){
 const candidates=[];
 for(let base=0;base<=maxM;base+=period)for(const r of residues)if(base+r<=maxM)candidates.push(base+r);
 const first=candidates.map(()=>null), probes=[];
 for(const [which,m] of candidates.entries())for(let i=0;i<=K;i++)probes.push([m+i,i,which]);
 probes.sort((a,b)=>a[0]-b[0]);
 const width=2*K+2, B=65536, carry=new Uint8Array(width);carry[0]=1;
 const arrays=[new Int32Array(B/32),new Int32Array(B/32),new Int32Array(B/32)];
 let ix=0;
 for(let lo=0;lo<=maxM+K;lo+=B){
   let a=arrays[0],b=arrays[1],c=arrays[2];a.fill(0);b.fill(-1);
   const by=Array.from({length:width},()=>[]);
   while(ix<probes.length && probes[ix][0]<lo+B){let [t,i,w]=probes[ix++];by[2*i+1].push([t-lo,i,w])}
   for(let j=1;j<width;j++){
     let seed=carry[j];
     for(let z=0;z<c.length;z++){
       let v=a[z]|b[z];v^=v<<1;v^=v<<2;v^=v<<4;v^=v<<8;v^=v<<16;
       c[z]=(v<<1)^(-seed);seed^=v>>>31;
     }
     carry[j]=seed;
     for(const [at,i,w] of by[j])if(((c[at>>>5]>>>(at%32))&1) && (first[w]===null || i<first[w]))first[w]=i;
     const old=a;a=b;b=c;c=old;
   }
 }
 const surviving=[],failureHistogram={};
 for(let w=0;w<candidates.length;w++){const i=first[w],m=candidates[w];if(i===null||m<=i)surviving.push(m);else{if(i<31)throw Error("prior screen mismatch");failureHistogram[i]=(failureHistogram[i]||0)+1}}
 return {maxM,K,candidates:candidates.length,surviving,failureHistogram}
}
const result=temporal(2**29,43);
assert.deepEqual(result.surviving,[0,4]);
assert.deepEqual(result.failureHistogram,{31:64,32:12,33:24,34:14,35:10,36:1,37:1,38:1});
console.log(JSON.stringify(result,null,2));
