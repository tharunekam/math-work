'use strict';
// node verify.cjs. Every probability and overlap comparison is rational.
const assert=require('node:assert/strict');
function gcd(a,b){while(b){const t=a%b;a=b;b=t}return a}
function F(a,b=1n){const g=gcd(a,b);return [a/g,b/g]}
function add(a,b){return F(a[0]*b[1]+b[0]*a[1],a[1]*b[1])}
function mul(a,b){return F(a[0]*b[0],a[1]*b[1])}
function div(a,b){return F(a[0]*b[1],a[1]*b[0])}
function le(a,b){return a[0]*b[1]<=b[0]*a[1]}
function show(a){return a[0]+'/'+a[1]}
const Y=47, primes=[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47];
const blocks=[[5,7],[11,13],[17,19]], k=blocks.length;
const bOf=primes.map(p=>blocks.findIndex(a=>a.includes(p)));
const total=primes.reduce((v,p)=>v*BigInt(p),1n);
const den0=primes.reduce((v,p,i)=>v*(bOf[i]<0?BigInt(p):1n),1n);
const hits=[], zs=new Map();let hitWeight=0n,sectorWeight=0n,allWeights=0n;
for(let m=0;m<2**primes.length;m++){
 let numerator=1n,denominator=1n,weight=1n,w0=1n,z=0;
 const marks=blocks.map(()=>[]);
 for(let i=0;i<primes.length;i++){
   const p=BigInt(primes[i]),j=bOf[i];
   if((m>>i)&1){
     numerator*=p-1n;denominator*=p;
     if(j<0)z|=1<<i;else marks[j].push(Number(p));
   }else{weight*=p-1n;if(j<0)w0*=p-1n}
 }
 allWeights+=weight;
 if(470n*numerator<160n*denominator || 470n*numerator>161n*denominator)continue;
 hitWeight+=weight;
 if(marks.some(a=>a.length!==1))continue;
 const t=marks.map(a=>a[0]);
 hits.push({z,t,weight,w0});
 zs.set(z,w0);sectorWeight+=weight;
}
assert.equal(allWeights,total);
assert(hits.length>0);
const d=blocks.map((_,i)=>{
 const fibers=new Map();
 for(const h of hits){
   const key=h.z+';'+h.t.filter((_,j)=>i!==j).join(',');
   fibers.set(key,1+(fibers.get(key)||0));
 }
 return Math.max(...fibers.values());
});
let epsilon=F(0n), overlap=F(0n);
for(const {z,t,weight,w0} of hits){
 const q=F(weight,hitWeight),mu0=F(w0,den0), bound=div(q,mu0);
 if(le(epsilon,bound))epsilon=bound;
 // All marked t_i imply prior upper by the independent ordinary probabilities.
 const coarse=div(F(total,hitWeight),F(t.reduce((v,p)=>v*BigInt(p),1n)));
 assert(le(bound,coarse));
 // One component is the ordinary independent-bit law. The other chooses z
 // deterministically (only prime 2 outside the blocks) and one independent
 // uniform prime per band. Weights 1/3 and 2/3.
 let comparison=F(weight,3n*total);
 if(z===1)comparison=add(comparison,F(2n,3n*8n));
 overlap=add(overlap, le(q,comparison)?q:comparison);
}
const pi0=F([...zs.values()].reduce((v,w)=>v+w,0n),den0);
const rhs=mul(mul(epsilon,pi0),F(2n*d.reduce((a,b)=>a*BigInt(b),1n)));
const lhs=F(overlap[0]**3n,overlap[1]**3n);
assert(le(lhs,rhs));
// A three-coordinate Latin relation with m symbols per block gives exactly
// m² supported cells, every deleted coordinate has a unique completion.
const m=13;let count=0;const projections=Array.from({length:3},()=>new Map());
for(let x=0;x<m;x++)for(let y=0;y<m;y++){
 const t=[x,y,(x+y)%m];count++;
 for(let i=0;i<3;i++){const sub=t.filter((_,j)=>j!==i).join(',');projections[i].set(sub,(projections[i].get(sub)||0)+1)}
}
assert.equal(count,m*m);assert(projections.every(a=>a.size===m*m&&Math.max(...a.values())===1));
const extra={symbols:m,cells:count,fibers:[1,1,1],uniformProductOverlap:show(F(1n,BigInt(m))),pointMixturesNeededForExactSupport:count};
console.log(JSON.stringify({Y,ratioWindow:['160/470','161/470'],blocks,ordinaryHit:show(F(hitWeight,total)),ordinarySingletonHit:show(F(sectorWeight,total)),conditionalSector:show(F(sectorWeight,hitWeight)),sectorMasks:hits.length,complements:zs.size,fibers:d,ordinaryFeasibleComplementMass:show(pi0),maximumDominatedCell:show(epsilon),twoComponentOverlap:show(overlap),overlapPowerUpper:show(rhs),synthetic:extra},null,2));