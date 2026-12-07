import {readFileSync} from 'node:fs';
import {cyclotomic} from '../../../certificates/rotation-divisibility/integral-diameter/triangle-census/cyclotomic.mjs';
import {fastInverse} from '../rank-one-towers/chart.mjs';
function excludeOutsideTriangles(axial,cyclotomic,fastInverse){
  const K=fastInverse(cyclotomic(240)),{one,zero,z,add,sub,mul,div,eq,key,abs2}=K;
  function lift(str){const [v,d]=str.split('/');return v.split('_').reduce((s,c,i)=>add(s,mul(K.rat(K.cn(BigInt(c)).v,BigInt(d)),z(2*i))),zero)}
  const real=axial.sites.map(x=>lift(x.point)),keys=new Set(real.map(key)),oneThird=K.rat(one.v,3n),twoThird=add(oneThird,oneThird),r2=mul(oneThird,oneThird),s=div(one,sub(z(80),z(-80)));
  if(!eq(abs2(s),oneThird))throw Error('wrong side length');
  const known=[zero,one,div(one,sub(one,z(80))),div(one,sub(one,z(-80)))],blocked=new Set(known.map(key));function type(w){if(blocked.has(key(w)))return 0;if(keys.has(key(w)))return 1;if([oneThird,twoThird].some(v=>eq(abs2(sub(w,v)),r2)))return 2;return 0}
  const rows=[];for(let i=0;i<real.length;i++){const x=real[i],yCandidates=[];for(let j=0;j<240;j++){const y=add(x,mul(s,z(j))),ty=type(y);if(!ty)continue;const completions=[];for(const sign of [-1,1]){const zz=add(x,mul(s,z(j+sign*40)));if(type(zz))completions.push(sign)}if(completions.length)throw Error('surviving outside triangle');yCandidates.push({j,type:ty})}rows.push({x:key(x),possibleAdjacentDirections:yCandidates})}
  return {field:240,realPins:real.length,directionsPerPin:240,distinctTriangles:0,rows};
}
const data=JSON.parse(readFileSync(new URL('./diamond-census.json',import.meta.url),'utf8'));
console.log(JSON.stringify(excludeOutsideTriangles(data.axial,cyclotomic,fastInverse),null,2));
