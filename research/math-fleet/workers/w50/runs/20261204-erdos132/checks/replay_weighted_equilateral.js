"use strict";
const assert=require("node:assert/strict");
const mod=(x,p)=>((x%p)+p)%p;
const stats={weightedFieldPairs:0,weightedSquareClasses:0,nonzeroEquilateral:0,explicitConverseWitnesses:0,failures:0};
for(const p of [3,5,7,11,13,17]){
  for(let w=1;w<p;w++){
    const roots=Array.from({length:p},(_,z)=>z).filter(z=>mod(z*z-3*w,p)===0);
    stats.weightedSquareClasses++;
    let found=false;
    for(let x=0;x<p;x++)for(let y=0;y<p;y++)for(let u=0;u<p;u++)for(let v=0;v<p;v++){
      const d=mod(x*x+w*y*y,p),e=mod(u*u+w*v*v,p),f=mod((x-u)**2+w*(y-v)**2,p),a=mod(x*v-y*u,p);
      assert.equal(mod(4*w*a*a-4*d*e+(d+e-f)**2,p),0);
      stats.weightedFieldPairs++;
      if(d!==0&&d===e&&e===f){found=true;stats.nonzeroEquilateral++;assert(roots.length>0);assert.equal(mod((2*w*a)**2-3*w*d*d,p),0)}
    }
    assert.equal(found,roots.length>0);
    for(const z of roots){const t=mod(4*w*w,p);assert(t!==0);assert.equal(mod(w*w+w*z*z,p),t);assert.equal(mod((2*w-w)**2+w*z*z,p),t);stats.explicitConverseWitnesses++}
  }
}
console.log(JSON.stringify(stats,null,2));
