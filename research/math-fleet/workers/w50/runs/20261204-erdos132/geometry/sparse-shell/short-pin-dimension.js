/* Projective shape dimensions by an exact finite-field Macaulay rank bound.
   Restrict squared hues to a rational linear space of codimension two.
   Cubic Gram minors and their multiples fill the test degree if and only if
   the displayed elimination matrix has full rank in that degree. */
'use strict';
const prime=251;
const mod=x=>(x%prime+prime)%prime;
const inv=Array.from({length:prime},(_,i)=>{for(let j=1;j<prime;j++)if(j*i%prime===1)return j;return 0;});
function compositions(sum,k){if(k===1)return [[sum]];const a=[];for(let i=0;i<=sum;i++)for(const t of compositions(sum-i,k-1))a.push([i,...t]);return a;}
function buildGrid(k,d,seed,drop=2){
 const m=k-drop,nodes=compositions(d,m),mon=compositions(d-3,m);
 let rng=seed;const next=()=>{rng=(Math.imul(rng,1664525)+1013904223)>>>0;return 1+rng%(prime-1);};
 const C=Array.from({length:drop},()=>Array.from({length:m},next));
 const pts=nodes.map(v=>[...v.slice(0,-1),1]),Xs=pts.map(x=>[...x,...C.map(w=>mod(w.reduce((s,a,j)=>s+a*x[j],0)))]);
 const add=pts.map(x=>mon.map(w=>mod(w.reduce((s,a,j)=>s*x[j]**a,1))));
 return {D:nodes.length,C,Xs,add,mon};
}
function grade(w,d=3,seed=1949,drop=2){
 const k=1+Math.max(...w);if(k<=2)return {degree:d,rank:0,cols:0,good:true};
 const n=(1+Math.sqrt(1+8*w.length))/2,N=n-1;
 const {D,C,Xs,add,mon}=buildGrid(k,d,seed,drop),G=[],ix=Array.from({length:n},()=>Array(n).fill(-1));
 let u=0;for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)ix[i][j]=ix[j][i]=w[u++];
 for(const X of Xs){const Gp=[];for(let i=1;i<n;i++)for(let j=1;j<n;j++)Gp.push(mod(X[ix[0][i]]+X[ix[0][j]]-(i===j?0:X[ix[i][j]])));G.push(Gp);}
 const tri=[];for(let c=2;c<N;c++)for(let b=1;b<c;b++)for(let a=0;a<b;a++)tri.push([a,b,c]);
 const piv=Array(D).fill(null);let rank=0;
 function insert(A){for(let i=0;i<D;i++)if(A[i]){
  const b=piv[i];if(b){const c=A[i];for(let j=i;j<D;j++)A[j]=mod(A[j]-c*b[j]);}else{const z=inv[A[i]];for(let j=i;j<D;j++)A[j]=A[j]*z%prime;piv[i]=A;return ++rank===D;}}
  return false;
 }
 for(let u=0;u<tri.length;u++)for(let v=0;v<=u;v++){
  const [a,b,c]=tri[u].map(i=>i*N),[x,y,z]=tri[v],base=G.map(t=>mod(t[a+x]*(t[b+y]*t[c+z]-t[b+z]*t[c+y])-t[a+y]*(t[b+x]*t[c+z]-t[b+z]*t[c+x])+t[a+z]*(t[b+x]*t[c+y]-t[b+y]*t[c+x])));
  if(base.every(x=>!x))continue;
  for(let m=0;m<mon.length;m++)if(insert(base.map((x,i)=>x*add[i][m]%prime)))return {degree:d,rank,cols:D,good:true};
 }
 return {degree:d,rank,cols:D,good:false};
}
module.exports={grade,buildGrid};if(require.main===module){const p=require(process.argv[2]).patterns;for(let i=0;i<p.length;i++)console.log(JSON.stringify({i,...grade(p[i],Number(process.argv[3]||3))}));}
