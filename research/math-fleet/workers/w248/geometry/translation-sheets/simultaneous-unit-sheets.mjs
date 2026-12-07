#!/usr/bin/env node
// Exclude the last possible gap between two unit lower-left sheet intervals.
// Coordinates of symbolic matrices are coefficient arrays over the integers.
import assert from 'node:assert/strict';

const range = count => Array.from({length:count},(_,i)=>i);
const gcd = (a,b) => b ? gcd(b,a%b) : Math.abs(a);
const add = (v,w,s=1) => v.map((x,i)=>x+s*w[i]);
const neg = v => v.map(x=>-x);
const norm = v => {
  const g=v.reduce(gcd,0)*Math.sign(v.find(x=>x)||1);
  return v.map(x=>x/(g||1));
};
const det2=([a,b,c,d])=>a*d-b*c;
const rows4=range(4).map(i=>range(4).map(j=>Number(i===j)));

function marks([a,b,c,d]) {
  return [[a,add(b,a),c,add(d,c)], [a,add(b,a,-1),c,add(d,c,-1)],
          [b,neg(a),d,neg(c)], [add(a,c),add(b,d),c,d],
          [add(a,c,-1),add(b,d,-1),c,d], [neg(c),neg(d),a,b]];
}
function sym([a,b,c,d]) {
  return [[a,b,c,d],[a,neg(b),neg(c),d],[d,neg(b),neg(c),a],[d,b,c,a]];
}
function forms([a,b,c,d]) {
  return [add(a,d),add(a,d,-1),add(b,c),add(b,c,-1),
          ...[-1,1].flatMap(i=>[-1,1].map(j=>add(add(a,d,i),c,j)))];
}
let matrixEntryMaximum=0, planeTestMaximum=0;
function algebra(modulus=0) {
  const md=x=>modulus ? (x%modulus+modulus)%modulus : x;
  const normalize=m=>{
    if(!modulus && m[0].length===1) {
      for(const [x] of m)matrixEntryMaximum=Math.max(matrixEntryMaximum,Math.abs(x));
    }
    return m.map(v=>v.map(md));
  };
  const code=m=>normalize(m).flat().join(',');
  const opposite=m=>m.map(neg);
  const key=m=>[code(m),code(opposite(m))].sort()[0];
  const orbit=m=>sym(m).map(key).sort()[0];
  const zero=v=>{
    if(!modulus && v.length===1)planeTestMaximum=Math.max(planeTestMaximum,Math.abs(v[0]));
    return v.every(x=>md(x)===0);
  };
  const plane=m=>forms(m).slice(0,2).some(zero);
  const dirty=m=>forms(m).some(zero);
  const neighbors=m=>marks(m).map(normalize);
  const targets=m=>new Set(neighbors(m).filter(y=>!dirty(y)&&orbit(y)!==orbit(m)).map(orbit));
  return {md,normalize,key,orbit,plane,dirty,neighbors,targets};
}

function quotientBall(seed,distance,G) {
  const all=new Map([[G.orbit(seed),seed]]);
  let frontier=[seed];
  for(let i=0;i<distance;i++) {
    const next=[];
    for(const x of frontier)for(const y of G.neighbors(x)){
      const k=G.orbit(y);
      if(!all.has(k)){all.set(k,y);next.push(y);}
    }
    frontier=next;
  }
  return all;
}

const G=algebra(),cent=[[0,1],[0,0],[2,0],[1,0]];
const base=quotientBall(cent,4,G),keys=[...base.keys()],N=keys.length,ind=new Map(keys.map((k,i)=>[k,i])),xs=[...base.values()];
const nb=xs.map(x=>G.neighbors(x).map(y=>ind.get(G.orbit(y))??-1));
function inconsistent(lowerSheet,higherSheet,nonidentity) {
 const lower=new Int16Array(N).fill(-100);
 const upper=new Int16Array(N).fill(100);
 for(let i=0;i<N;i++) {
  if(higherSheet[i])lower[i]=1;
  if(lowerSheet[i])upper[i]=0;
 }
 for(let step=0;step<200;step++) {
  let changed=false;
  for(let i=0;i<N;i++) {
   const neighbors=nb[i];
   let lo=lower[i],hi=upper[i];
   for(const j of neighbors)if(j>=0) {
    lo=Math.max(lo,lower[j]-1);
    hi=Math.min(hi,upper[j]+1);
   }
   if(nonidentity[i]||lo>=1)for(const start of [0,3]) {
    const source=neighbors.slice(start,start+3);
    if(source.every(j=>j>=0))lo=Math.max(lo,1+Math.min(...source.map(j=>lower[j])));
   }
   if(lo>hi)return true;
   if(lo!==lower[i]||hi!==upper[i]) {
    lower[i]=lo;upper[i]=hi;changed=true;
   }
  }
  if(!changed)return false;
 }
 throw Error('distance intervals failed to stabilize');
}
function census(n,q){
 const evalv=v=>n?(v[0]+v[1]*q)%n:v;
 const eq=(v,k)=>n?(evalv(v)-k)%n===0:v[1]===0&&v[0]===k;
 const equal=(u,v,s)=>n?(evalv(u)+s*evalv(v))%n===0:u.every((w,i)=>w+s*v[i]===0);
 const pl=xs.map(([a,b,c,d])=>equal(a,d,1)||equal(a,d,-1));
 return [xs.map((x,i)=>!pl[i]&&(eq(x[2],2)||eq(x[2],-2))),xs.map((x,i)=>!pl[i]&&(eq(x[2],1)||eq(x[2],-1))), xs.map(x=>!eq(x[1],0)||!eq(x[2],0))];
}

const all=new Map();
for(const [a,b,c,d] of xs){
 for(const v of [add(a,d,1),add(a,d,-1),b,c,...[-2,-1,1,2].map(k=>add(c,[k,0],-1))]){
  if(v.some(x=>x))all.set(v.join(','),v);
 }
}
const slopes=new Map();
for(const v of all.values()){
 const p=norm(v),k=v.reduce(gcd,0),id=p.join(',');
 if(!slopes.has(id))slopes.set(id,new Set());
 for(let e=1;e<=k;e++)if(k%e===0)slopes.get(id).add(e);
}
let bound=0;for(const a of all.values())for(const b of all.values())bound=Math.max(bound,Math.abs(a[0]*b[1]-a[1]*b[0]));
function symbolic(p=null,e=1){
 const zero=v=>!v.some(x=>x)||(p&&norm(v).join(',')===p&&v.reduce(gcd,0)%e===0);
 const eq=(v,k)=>zero(add(v,[k,0],-1));
 const plane=xs.map(([a,b,c,d])=>zero(add(a,d))||zero(add(a,d,-1)));
 const lo=xs.map((x,i)=>!plane[i]&&(eq(x[2],2)||eq(x[2],-2)));
 const hi=xs.map((x,i)=>!plane[i]&&(eq(x[2],1)||eq(x[2],-1)));
 const noid=xs.map(x=>!zero(x[1])||!zero(x[2]));return inconsistent(lo,hi,noid);
}
let count=1,bad=[];assert(symbolic());
for(const [p,orders] of slopes)if(p!=='1,0'&&p!=='0,1')
 for(const ord of orders){count++;if(!symbolic(p,ord))bad.push({p,ord})}
assert.deepEqual(bad,[]);
const small=[];
for(let n=7;n<=bound;n+=2) {
 const parameters=new Set();
 for(let t=1;t<n;t++)if(gcd(t,n)===1)parameters.add(t*t%n);
 for(const z of parameters)assert(inconsistent(...census(n,z)));
 small.push({n,squareUnits:parameters.size});
}
const result={radius:4,vertices:N,integerForms:all.size,primitiveDirections:slopes.size,
 determinantBound:bound,largestContent:Math.max(...[...all.values()].map(v=>v.reduce(gcd,0))),
 genericAndTorsionCases:count,unresolved:bad,small};
assert.deepEqual([N,all.size,slopes.size,bound,count],[194,87,34,44,41]);
console.log(JSON.stringify(result,null,2));
