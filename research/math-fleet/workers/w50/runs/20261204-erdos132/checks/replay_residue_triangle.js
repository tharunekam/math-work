"use strict";
const assert = require("node:assert/strict");
const c={fieldPairs:0,nonzeroEquilateral:0,nonSquareFieldPairs:0,integerConfigurations:0,lightTripleCertificates:0,failures:0};
const mod=(x,p)=>((x%p)+p)%p;
for(const p of [5,7,11,13,19,23,31,43]){
  const hasRoot=Array.from({length:p},(_,z)=>mod(z*z-3,p)).includes(0);
  for(let x=0;x<p;x++)for(let y=0;y<p;y++)for(let u=0;u<p;u++)for(let v=0;v<p;v++){
    const d=mod(x*x+y*y,p),e=mod(u*u+v*v,p),f=mod((x-u)**2+(y-v)**2,p),a=mod(x*v-y*u,p);
    assert.equal(mod(4*a*a-4*d*e+(d+e-f)**2,p),0);
    c.fieldPairs++;
    if(!hasRoot)c.nonSquareFieldPairs++;
    if(d!==0&&d===e&&e===f){
      c.nonzeroEquilateral++;
      assert(hasRoot);
      assert.equal(mod(4*a*a-3*d*d,p),0);
    }
  }
}
let state=132;
function rand(n){state=(Math.imul(1664525,state)+1013904223)>>>0;return state%n}
for(let trial=0;trial<30000;trial++){
  const p=[3,7,11,19][trial%4],n=5+rand(20),s=new Map();
  const put=(a,b)=>s.set(a+","+b,[a,b]);
  put(0,0);put(p,0);put(0,p);
  while(s.size<n)put(rand(101)-50,rand(101)-50);
  const pts=[...s.values()],ds=new Map(),cells=new Map();
  for(const [x,y] of pts){const k=mod(x,p)+","+mod(y,p);cells.set(k,(cells.get(k)||0)+1)}
  let mass=0;
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){
    const d=(pts[i][0]-pts[j][0])**2+(pts[i][1]-pts[j][1])**2;
    ds.set(d,(ds.get(d)||0)+1);if(d%p===0)mass++;
  }
  assert.equal(mass,[...cells.values()].reduce((a,k)=>a+k*(k-1)/2,0));
  c.integerConfigurations++;
  if(mass<=n&&[...cells.values()].some(k=>k>=3)){
    c.lightTripleCertificates++;
    assert([...ds].filter(([d,m])=>m<=n&&d%p===0).length>=2);
  }
}
console.log(JSON.stringify(c,null,2));
