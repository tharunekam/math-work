'use strict';
const {denseCongruenceClasses}=require('./positive-direction-integral-census.cjs');
const {level}=require('./euclidean-translation-certificates.cjs');
const {smallK}=require('./verify-principal-and-cusp-through-50.cjs');
// Exact through L for every nonintegral translation spelling. Keep shortest lengths per residue.
function collect(L,minN,lo,hi){
 if(!Number.isInteger(L)||L%2||L>52||minN<1341||lo<minN||hi<lo)throw Error('unsupported interval');
 const tabs=new Map();
 const cap=denseCongruenceClasses(L/2,lo,0,2**20,null,(n,sign,a,b,c,d,len)=>{
  if(len>L)return;let e=Math.abs((b*c-a*d)%n);e=Math.min(e,n-e);
  let t=tabs.get(n);if(!t){t=new Uint8Array(1+Math.floor(n/2));t.fill(255);tabs.set(n,t);}if(len<t[e])t[e]=len;
 },{translationsOnly:true,acceptLevel:n=>n<=hi});
 const rows=[];let powers=0,pairs=0,volume=0,mixed=0;
 for(const [n,t] of [...tabs].sort((a,b)=>a[0]-b[0])){
  let big=0,hist=Array(L+1).fill(0);
  for(let e=L+1;e<t.length;e++)if(t[e]<=L){big++;hist[t[e]]++;}
  if(!big)continue;powers+=big;
  if(smallK(n,64).diameterTooLarge)throw Error('volume cutoff');
  const ks=[];let candidates=0,ruledByVolume=0,ruledByMixed=0;
  for(let k=27;200*k<=93*n;k++){
   const matches=[-1,0,1].some(j=>{const r=(2*k+j)%n,e=Math.min(r,n-r);if(e<=L)throw Error('gap range');return t[e]<=L;});
   if(!matches)continue;candidates++;if(k<64&&smallK(n,k).diameterTooLarge){ruledByVolume++;continue;}
   if(t[k]<=L&&t[k]<=k){ruledByMixed++;continue;}ks.push(k);
  }
  pairs+=candidates;volume+=ruledByVolume;mixed+=ruledByMixed;
  rows.push({n,big,hist:hist.map((v,i)=>[i,v]).filter(x=>x[1]),candidates,ruledByVolume,ruledByMixed,ks});
 }
 const {levels,...scan}=cap;return {L,minN,lo,hi,scan,powers,pairs,volume,mixed,rows};
}
function certify(z){const rows=z.rows.map(v=>{const r=level(v.n,v.ks);return {n:v.n,candidates:v.candidates,volume:v.ruledByVolume,exactShortOrEqual:v.ruledByMixed,...r};});return {L:z.L,minN:z.minN,lo:z.lo,hi:z.hi,scan:z.scan,powers:z.powers,pairs:z.pairs,volume:z.volume,mixed:z.mixed,frameShort:rows.reduce((s,r)=>s+r.short,0),frameEqual:rows.reduce((s,r)=>s+r.equal,0),remaining:rows.reduce((s,r)=>s+r.difficult.length,0),rows};}
if(require.main===module){const [lo,hi]=process.argv.slice(2).map(Number);console.log(JSON.stringify(certify(collect(52,1341,lo,hi))));}
module.exports={collect,certify};
