'use strict';
function catalogue(assert){
  const A=[[1,0],[0,1],[-1,1],[-1,0],[0,-1],[1,-1]],old=[1,3,4],axes=[[1,0],[0,1],[-1,1],[1,1],[-1,2],[-2,1]];
  const norm=(a,b)=>a*a+a*b+b*b,gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
  function field(r){
    let coeff=1;if(!r){r=1;coeff=0;}
    for(let p=2;p*p<=r;p++)while(r%(p*p)===0){r/=p*p;coeff*=p;}
    function val(a,b,q){if(r===1){a+=b;b=0;}assert([a,b,q].every(Number.isSafeInteger));assert(q>0);const g=gcd(gcd(a,b),q);return [a/g,b/g,q/g];}
    const add=(x,y)=>val(x[0]*y[2]+x[2]*y[0],x[1]*y[2]+x[2]*y[1],x[2]*y[2]),scale=(x,n)=>val(x[0]*n,x[1]*n,x[2]),mul=(x,y)=>val(x[0]*y[0]+r*x[1]*y[1],x[0]*y[1]+x[1]*y[0],x[2]*y[2]),key=x=>x[1]?x[0]+'+'+x[1]+'sqrt'+r+'/'+x[2]:x[0]+'/'+x[2];
    return {val,coeff,add,scale,mul,key};
  }
  const points=new Map(),orbits=new Map(),sizes={};
  function record(F,z){
    const {val,scale,add,mul,key}=F,n=(a,b)=>add(add(mul(a,a),mul(a,b)),mul(b,b)),pk=v=>v.map(key).join(';'),id=pk(z);
    if(['0/1','1/1'].includes(key(n(...z)))||points.has(id))return;
    const ds=new Set(old.map(x=>key(val(x,0,1))));
    for(const [x,y] of A)ds.add(key(n(add(z[0],val(-x,0,1)),add(z[1],val(-y,0,1)))));
    const orbit=new Set();let [a,b]=z;
    for(let i=0;i<6;i++){orbit.add(pk([a,b]));orbit.add(pk([add(a,b),scale(b,-1)]));[a,b]=[scale(b,-1),add(a,b)];}
    const rep=[...orbit].sort()[0],irr=z.some(x=>x[1]!==0);points.set(id,rep);
    if(!orbits.has(rep))orbits.set(rep,{orbit,seen:new Set(),q:ds.size,irr});
    const h=orbits.get(rep);assert.equal(h.q,ds.size);assert.equal(h.irr,irr);h.seen.add(id);
  }
  for(let i=0;i<6;i++)for(let j=i+1;j<6;j++){const [a,b]=A[j].map((v,k)=>v-A[i][k]),v=[a,b],B=[-a-2*b,2*a+b],D=norm(a,b);
    for(const r of old)for(const s of old){const g=D+r-s,H=4*D*r-g*g;if(H<0)continue;const F=field(3*H);for(const sign of [-1,1])record(F,v.map((h,k)=>F.val(6*D*A[i][k]+3*g*h,sign*B[k]*F.coeff,6*D)));}
  }
  for(const [a,b] of axes){const D=norm(a,b);for(const [x,y] of A)for(const r of old){const l=2*a*x+a*y+b*x+2*b*y,H=l*l-4*D*(1-r);if(H<0)continue;const F=field(H);for(const sign of [-1,1])record(F,[a,b].map(h=>F.val(h*l,sign*h*F.coeff,2*D)));}}
  for(const h of orbits.values()){assert.deepEqual([...h.seen].sort(),[...h.orbit].sort());const k=(h.irr?'irrational':'rational')+'/'+h.q;(sizes[k]??=[]).push(h.seen.size);}
  for(const s of Object.values(sizes))s.sort((a,b)=>a-b);
  assert.equal(points.size,156);assert.equal(orbits.size,19);assert.equal([...points.values()].filter(k=>orbits.get(k).irr).length,126);
  const expected={'rational/4':[6],'rational/5':[6],'rational/6':[6],'rational/7':[12],'irrational/5':[6,6,6,6,6],'irrational/6':[6,6,6,6],'irrational/7':[12,12,12,12,12,12]};
  assert.deepEqual(Object.keys(sizes).sort(),Object.keys(expected).sort());for(const k of Object.keys(expected))assert.deepEqual(sizes[k],expected[k]);
  return {points:points.size,orbits:orbits.size,orbitSizes:sizes};
}
console.log(JSON.stringify(catalogue(require('node:assert/strict')),null,2));
