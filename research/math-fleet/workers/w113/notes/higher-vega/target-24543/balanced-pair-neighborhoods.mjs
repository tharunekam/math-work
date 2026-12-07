import assert from 'node:assert/strict';
import {endpointMinimum} from './audit-sharp-prices.mjs';
import {readFileSync,writeFileSync} from 'node:fs';
import {physicalAdj,blocks} from '../capacity-price-cones/generate-price-forest.mjs';

const read=name=>JSON.parse(readFileSync(new URL(name,import.meta.url)));
const seed=read('price-forest.json'),A=physicalAdj(),nb=blocks({sites:seed.sites},A).nb;
for(let i=0;i<A.length;i++)for(let j=0;j<A.length;j++){assert.equal(A[i]>>j&1,A[j]>>i&1);if(i===j)assert.equal(A[i]>>i&1,0);if(A[i]>>j&1)assert.equal(A[i]&A[j],0);}
function gcd(a,b){while(b)[a,b]=[b,a%b];return a;}
function fraction(a,b){const d=gcd(a,b);return [a/d,b/d];}
function ordered(x,y){let value=0;for(let i=0;i<nb.length;i++)for(let j=0;j<nb.length;j++)if(nb[i]>>j&1)value+=x[i]*y[j];return value;}
const mass=v=>v.reduce((s,x)=>s+x,0);
let roots=0,positiveRoots=0,controls=0,positivePairs=0,best=[0,1],maximizers=0,bestExample=null;
const all=new Set(),centers=new Map();
let exactRoots=0;
for(let chunk=0;chunk<6;chunk++)for(const r of read('all-sharp-cut-'+chunk+'.json')){
 roots++;let positive=false,positiveExact=false;
 for(let i=0;i<r.vertices.length;i++)for(let j=0;j<=i;j++){
   controls++;
   const v=r.vertices[i],w=r.vertices[j],s=mass(v),t=mass(w),a=r.labelsByVector[v.join(',')],b=r.labelsByVector[w.join(',')];
   for(const [point,cap,m] of [[a,v,s],[b,w,t]])for(const y of point){assert.equal(mass(y),m);assert.ok(y.every((c,k)=>Number.isSafeInteger(c)&&0<=c&&c<=2*cap[k]));}
   const gap=8*s*t-25*(ordered(a[0],b[0])+ordered(a[1],b[1]));assert.ok(gap>=0);
   if(i===j)assert.equal(gap,0);
   const center=v.map((a,k)=>a*t+w[k]*s),g=center.reduce(gcd,0),primitive=center.map(x=>x/g),key=primitive.join(',');
   if(!centers.has(key)){
     const z=endpointMinimum(primitive,nb);
     centers.set(key,{point:primitive,best:fraction(z.best,z.den),half:z.minimizers[0],sites:z.sites});
   }
   const z=centers.get(key);assert.ok(50*z.best[0]<=z.best[1]);
   if(50*z.best[0]<z.best[1])positiveExact=true;
   if(!gap)continue;
   positivePairs++;positive=true;
   const radius=fraction(gap,200*s*t);
   all.add(primitive.join(','));
   const diff=radius[0]*best[1]-best[0]*radius[1];
   if(diff>0){best=radius;maximizers=0;bestExample={root:r.index,owner:r.I,signedMask:r.U,first:v,second:w,primitiveCenter:primitive,physicalSites:seed.sites};}
   if(diff>=0)maximizers++;
 }
 if(positive)positiveRoots++;if(positiveExact)exactRoots++;
}
const costs=[...centers.values()].sort((a,b)=>a.best[0]*b.best[1]-b.best[0]*a.best[1]);
const verifiedCenters=[];
for(const q of costs) {
  if(50*q.best[0]===q.best[1])continue;
  const [mask,pivot,residual]=q.half,y=q.point.map(()=>0),s=mass(q.point);
  q.sites.forEach((a,j)=>{y[a]=(mask>>j&1)?2*q.point[a]:j===pivot?residual:0;});
  assert.equal(mass(y),s);assert.ok(y.every((a,i)=>0<=a&&a<=2*q.point[i]));
  assert.equal(ordered(y,y)*q.best[1],8*s*s*q.best[0]);
  verifiedCenters.push([q.point,y,q.best]);
}
if(process.argv[2])writeFileSync(process.argv[2],JSON.stringify({physicalSites:seed.sites,centers:verifiedCenters})+'\n');
const v=costs[0],opt=v.best,linear=fraction(4*(opt[1]-50*opt[0]),50*opt[1]);
console.log(JSON.stringify({roots,complete_distinct_midpoints:costs.length,roots_with_actual_strict_midpoint:exactRoots,actual_strict_midpoints:costs.filter(q=>50*q.best[0]<q.best[1]).length,best_actual_midpoint:v,best_actual_linear_radius:linear,roots_with_positive_radius:positiveRoots,controls,positive_pairs:positivePairs,distinct_positive_centers:all.size,maximum_midpoint_linear_radius:best,midpoint_maximizers:maximizers,example:bestExample},null,2));
