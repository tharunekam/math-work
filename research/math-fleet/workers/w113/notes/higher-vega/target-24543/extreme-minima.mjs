import assert from 'node:assert/strict';
import {endpointMinimum} from './audit-sharp-prices.mjs';
export function extremeMinima(vertices,neighbors) {
 const eq=[],nonSimple=[],sample={}; let runner=null;
 function gcd(a,b){return b?gcd(b,a%b):a;}
 for(let i=0;i<vertices.length;i++){
  const v=vertices[i],S=v.reduce((s,x)=>s+x,0);
  assert.ok(S>0&&S*S<2147483647&&v.every(a=>Number.isSafeInteger(a)&&a>=0));
  const result=endpointMinimum(v,neighbors),{best,den,sites,minimizers}=result;
  assert.ok(Number.isSafeInteger(best)&&50*best<=den);
  if(50*best===den){
   const mask=sites.reduce((s,j)=>s|(1<<j),0);
   const balanced=sites.length===5&&sites.every(j=>v[j]===v[sites[0]]&&sites.filter(k=>neighbors[j]>>k&1).length===2);
   const [full,pivot,r]=minimizers[0];const physicalFull=sites.reduce((s,j,h)=>s|(((full>>h)&1)<<j),0);
   const entry={index:i,vector:v,support_mask:mask,minimizing_endpoints:minimizers.length,one_minimizer:[physicalFull,pivot<0?-1:sites[pivot],r]};
   eq.push(entry);if(!balanced)nonSimple.push(entry);
  }else if(!runner||BigInt(best)*BigInt(runner.den)>BigInt(den)*BigInt(runner.num)){
   const g=gcd(best,den);runner={num:best/g,den:den/g,index:i};
  }
  const key=sites.length;sample[key]=(sample[key]||0)+1;
 }
 return {extreme_points:vertices.length,sharp_points:eq.length,sharp:eq,sharp_beyond_balanced_pentagons:nonSimple,largest_strict_cost:runner,support_size_histogram:sample};
}
