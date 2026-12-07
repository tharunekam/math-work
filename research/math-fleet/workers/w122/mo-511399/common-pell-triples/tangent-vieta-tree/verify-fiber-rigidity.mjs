import {readFileSync} from 'node:fs';
import assert from 'node:assert/strict';
import {genericCover} from '../../sadowski-special-fibers/verify_generic_norm_cover.mjs';
import {solve,checkAll} from '../../projective-grids/complete-three-fibers.mjs';

const expected=JSON.parse(readFileSync(new URL('fiber-rigidity.json',import.meta.url)));
const integerOrder=(a,b)=>a<b?-1:a>b?1:0;

// These numerical inputs are small enough for exact trial division.
// Keep exact integer arithmetic for the whole trial-division certificate.
function kernel(n){
  let product=1n;
  for(let p=2n;p*p<=n;p+=(p===2n?1n:2n)){
    let odd=false;
    while(n%p===0n){n/=p;odd=!odd;}
    if(odd)product*=p;
  }
  return product*n;
}

const projections=[];
for(const model of expected.models){
  assert.deepEqual(genericCover(model.abc),model);
  const xs=model.marks.map(([x])=>Number(x));
  for(const c of model.abc){
    const fixed=model.abc.filter(a=>a!==c);
    for(let i=0;i<xs.length;i++)for(let j=i+1;j<xs.length;j++)for(let k=j+1;k<xs.length;k++){
      const inputs=[xs[i],xs[j],xs[k]];
      const row=expected.projections[projections.length];
      assert.ok(Number.isInteger(row.center)&&row.center>=0&&row.center<3);
      const order=[row.center,...[0,1,2].filter(t=>t!==row.center)];
      const heights=order.map(t=>inputs[t]);
      const ds=heights.map(x=>String(kernel(1n+BigInt(c)*BigInt(x))));
      const result=solve(heights,ds,true);
      const checked=checkAll(heights,[result],[ds]);
      const allowed=result.sol.map(BigInt).sort(integerOrder).map(String);
      for(const z of allowed){
        const n=BigInt(z);
        assert.ok(n>0n&&heights.every((x,t)=>kernel(1n+n*BigInt(x))===BigInt(ds[t])));
      }
      projections.push({fixed,original:c,inputs,center:row.center,allowed,
        orbit_pairs:checked.pairs,max_index:checked.max_index});
    }
  }
}
assert.deepEqual(projections,expected.projections);
console.log(JSON.stringify({models:expected.models.length,projections:projections.length,
  projection_orbit_pairs:projections.reduce((v,r)=>v+r.orbit_pairs,0)}));
