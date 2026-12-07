import assert from 'node:assert/strict';
const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
export function maximalPentagonBlowups(nb) {
 const n=nb.length,all=[];
 for(let mask=0;mask<2**n;mask++){
  const blocks=new Map();
  for(let i=0;i<n;i++)if(mask>>i&1){const key=nb[i]&mask;if(!blocks.has(key))blocks.set(key,[]);blocks.get(key).push(i);}
  const parts=[...blocks.values()];
  if(parts.length===5&&parts.every(g=>parts.filter(h=>nb[g[0]]>>h[0]&1).length===2))all.push({mask,parts});
 }
 return {support_count:all.length,maximal:all.filter(a=>!all.some(b=>a.mask!==b.mask&&(a.mask&b.mask)===a.mask))};
}
function det(a){
 if(!a.length)return 1;
 if(a.length===1)return a[0][0];
 if(a.length===2)return a[0][0]*a[1][1]-a[0][1]*a[1][0];
 if(a.length===3)return a[0][0]*(a[1][1]*a[2][2]-a[1][2]*a[2][1])-a[0][1]*(a[1][0]*a[2][2]-a[1][2]*a[2][0])+a[0][2]*(a[1][0]*a[2][1]-a[1][1]*a[2][0]);
 throw Error('more than three free within-part coordinates');
}
export function balancedCutVertices(nb,maximal,rows){
 const n=nb.length,out=new Map();let nonempty=0;
 for(const {mask,parts} of maximal){
  const movable=parts.flatMap(g=>g.slice(1).map(i=>[i,g[0]])),d=movable.length;
  const equalityBase=parts.map(g=>g[0]);
  const projected=new Map();
  function project(r){
   const a=[equalityBase.reduce((s,j)=>s+r[j],0),...movable.map(([j,k])=>r[j]-r[k])];
   const g=a.reduce(gcd,0);if(g)projected.set(a.map(x=>x/g).join(),a.map(x=>x/g));
  }
  for(const g of parts)if(g.length>1)for(const k of g)project(Array.from({length:n},(_,i)=>Number(i===k)));
  let empty=false;
  for(const row of rows){
   const mx=parts.reduce((s,g)=>s+Math.max(...g.map(k=>row[k])),0);
   if(mx<0){empty=true;break;}
   if(parts.reduce((s,g)=>s+Math.min(...g.map(k=>row[k])),0)<0)project(row);
  }
  if(empty)continue;
  const H=[...projected.values()];let seen=false;
  function test(active){
   const A=active.map(r=>r.slice(1)),b=active.map(r=>-r[0]),D=det(A);
   if(!D)return;
   const sign=Math.sign(D),den=Math.abs(D),num=movable.map((_,k)=>sign*det(A.map((r,i)=>r.map((x,j)=>j===k?b[i]:x))));
   if(!H.every(r=>{const z=r[0]*den+num.reduce((s,x,j)=>s+r[j+1]*x,0);assert.ok(Number.isSafeInteger(z));return z>=0;}))return;
   const v=nb.map(()=>0);for(const k of equalityBase)v[k]=den;
   movable.forEach(([i,k],j)=>{v[i]=num[j];v[k]-=num[j];});assert.ok(v.every(x=>Number.isSafeInteger(x)&&x>=0));
   assert.ok(rows.every(r=>r.reduce((s,x,j)=>s+x*v[j],0)>=0));
   const g=v.reduce(gcd,0),vv=v.map(x=>x/g);out.set(vv.join(),vv);seen=true;
  }
  function select(k,active){if(active.length===d){test(active);return;}for(let i=k;i<=H.length-d+active.length;i++)select(i+1,[...active,H[i]]);}
  select(0,[]);if(seen)nonempty++;
 }
 return {intersecting_maximal_supports:nonempty,vertices:[...out.values()]};
}
