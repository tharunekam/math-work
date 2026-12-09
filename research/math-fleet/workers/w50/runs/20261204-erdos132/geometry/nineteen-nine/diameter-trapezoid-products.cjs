'use strict';

const {positiveCubicRows}=require('./marked-convex-gram-span.cjs');
const {impossible}=require('./positive-rank-cone.cjs');

// The supplied pins are in strict convex cyclic order.
function diameterTrapezoids(n,edges) {
 const id=Array.from({length:n},()=>Array(n).fill(-1));
 let next=0;
 for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)id[a][b]=id[b][a]=next++;
 const diameter=new Set(edges.map(([a,b])=>id[a][b]));
 const result=[];
 for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++)for(let d=c+1;d<n;d++) {
  if(!diameter.has(id[a][c])||!diameter.has(id[b][d]))continue;
  result.push([id[a][b],id[c][d],id[a][d],id[b][c]]);
  result.push([id[a][d],id[b][c],id[a][b],id[c][d]]);
 }
 return result;
}

// A fixed opposite-side rank r gives x_a*x_b=(x_D-x_r)^2
// in squared distance variables. All consecutive squared-distance gaps are positive.
function trapezoidProductGram(n,edges,K=9) {
 const quads=diameterTrapezoids(n,edges);
 const monomials=[];
 for(let i=0;i<K;i++)for(let j=i;j<K;j++)monomials.push([i,j]);
 const rowCache=new Map(),jointCache=new Map();
 function row(r,a,b) {
  const key=r+':'+Math.min(a,b)+':'+Math.max(a,b);
  let coefficients=rowCache.get(key);
  if(!coefficients) {
   coefficients=monomials.map(([i,j])=>{
    const coefficient=(x,y)=>Number(x<=a&&y<=b)-Number(x>r&&y>r);
    return coefficient(i,j)+(i===j?0:coefficient(j,i));
   });
   rowCache.set(key,coefficients);
  }
  return [key,coefficients];
 }
 return dom=>{
  const found=new Map();
  for(const [u,v,a,b] of quads) {
   if(dom[u]!==dom[v]||(dom[u]&(dom[u]-1))||(dom[a]&(dom[a]-1))||(dom[b]&(dom[b]-1)))continue;
   const [key,coefficients]=row(31-Math.clz32(dom[u]),31-Math.clz32(dom[a]),31-Math.clz32(dom[b]));
   found.set(key,coefficients);
  }
  if(!found.size)return true;
  const keys=[...found.keys()].sort(),key=keys.join('|');
  let ok=jointCache.get(key);
  if(ok===undefined) {
   // This shared routine tests positivity of the monomials, independently of their degree.
   ok=positiveCubicRows(keys.map(k=>found.get(k).slice()));
   if(jointCache.size<100000)jointCache.set(key,ok);
  }
  return ok;
 };
}

// D^2-r^2 strictly decreases as the opposite-side length r increases.
// The logarithms of consecutive positive length levels have positive gaps.
function trapezoidProductOrder(n,edges,K=9) {
 const quads=diameterTrapezoids(n,edges),cache=new Map();
 return dom=>{
  const records=[];
  for(const [u,v,a,b] of quads)if(dom[u]===dom[v]&&!(dom[u]&(dom[u]-1))) {
   records.push([
    31-Math.clz32(dom[u]),
    31-Math.clz32(dom[a]&-dom[a]),
    31-Math.clz32(dom[b]&-dom[b]),
    31-Math.clz32(dom[a]),
    31-Math.clz32(dom[b])
   ]);
  }
  const key=records.map(r=>r.join(',')).sort().join('|');
  let ok=cache.get(key);
  if(ok!==undefined)return ok;
  const rows=[];
  for(let i=0;i<records.length;i++)for(let j=0;j<i;j++) {
   const a=records[i],b=records[j];
   if(a[0]===b[0])continue;
   const [largerProduct,smallerProduct]=a[0]<b[0]?[a,b]:[b,a];
   rows.push(Array.from({length:K-1},(_,k)=>
    Number(k<largerProduct[3])+Number(k<largerProduct[4])
    -Number(k<smallerProduct[1])-Number(k<smallerProduct[2])));
  }
  ok=!impossible(rows,K-1);
  if(cache.size<100000)cache.set(key,ok);
  return ok;
 };
}

module.exports={trapezoidProductGram,trapezoidProductOrder};
