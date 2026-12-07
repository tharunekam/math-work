import {readFileSync,writeFileSync} from 'node:fs';
import assert from 'node:assert/strict';
import {physicalAdj,blocks} from '../capacity-price-cones/generate-price-forest.mjs';
import {endpointMinimum} from './audit-sharp-prices.mjs';
import {pentagonParts} from './weighted-pentagon-menu.mjs';
const read=n=>JSON.parse(readFileSync(new URL(n,import.meta.url))),seed=read('price-forest.json'),nb=blocks({sites:seed.sites},physicalAdj()).nb,n=nb.length;
const sum=a=>a.reduce((s,x)=>s+x,0),gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
function o(x,y){let s=0;for(let i=0;i<n;i++)for(let j=0;j<n;j++)if(nb[i]>>j&1)s+=x[i]*y[j];return s;}
function halves(v){
 const hit=endpointMinimum(v,nb),res=[];
 for(const [mask,pivot,r] of hit.minimizers){const y=v.map(()=>0);hit.sites.forEach((i,j)=>{y[i]=(mask>>j&1)?2*v[i]:pivot===j?r:0;});res.push(y);}
 return {halves:res,e:[hit.best,hit.den]};
}
const costs=new Map(),out=[],tally={pairs:0,exact_pentagon_segments:0,positive_mixed_segments:0,margin_from_midpoint:0,one_policy_each_side:0,open_cases:0,equality_midpoints_on_nonpentagons:0};
for(let h=0;h<6;h++)for(const row of read('all-sharp-cut-'+h+'.json')){
 const cases=[];
 for(let i=0;i<row.vertices.length;i++)for(let j=0;j<=i;j++){
  const v=row.vertices[i],w=row.vertices[j],s=sum(v),t=sum(w),u=v.map((a,k)=>a*t+w[k]*s),g=u.reduce(gcd,0),mid=u.map(a=>a/g),sm=sum(mid);
  const x=row.labelsByVector[v.join(',')],z=row.labelsByVector[w.join(',')];tally.pairs++;
  const gap=8*s*t-25*(o(x[0],z[0])+o(x[1],z[1]));
  const balanced=pentagonParts(mid,nb)!==null;
  if(balanced){tally.exact_pentagon_segments++;assert.equal(gap,0);continue;}
  if(gap>0){tally.positive_mixed_segments++;continue;}
  const k=mid.join(',');if(!costs.has(k))costs.set(k,halves(mid));const {halves:H,e:[a,b]}=costs.get(k);if(50*a===b){tally.equality_midpoints_on_nonpentagons++;tally.open_cases++;cases.push([i,j,null]);continue;}
  assert.ok(50*a<b);const L=H.map(y=>[o(x[0],y),o(x[1],y),o(z[0],y),o(z[1],y)]);
  let solution=null;
  for(let p=0;!solution&&p<H.length;p++)for(let q=0;q<H.length;q++){
    if(25*(L[p][0]+L[q][1])>8*s*sm||25*(L[p][2]+L[q][3])>8*t*sm)continue;
    solution=[H[p],H[q]];break;
  }
  if(solution)tally.margin_from_midpoint++;
  else {
    function side(cap,mass){
      const key=cap.join(',');if(!costs.has(key))costs.set(key,halves(cap));
      for(const h of costs.get(key).halves)for(const y of H)if(25*o(h,y)<=4*mass*sm)return [h,y];
      return null;
    }
    const a=side(v,s),b=side(w,t);
    if(a&&b){solution={left:a,right:b};tally.one_policy_each_side++;}
    else tally.open_cases++;
  }
  cases.push([i,j,solution]);
 }
 out.push({index:row.index,cases});
}
console.log(JSON.stringify(tally));
if(process.argv[2])writeFileSync(process.argv[2],JSON.stringify(out)+'\n');
