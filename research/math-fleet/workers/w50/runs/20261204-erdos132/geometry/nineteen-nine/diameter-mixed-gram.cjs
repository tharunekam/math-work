'use strict';
const {positiveCubicRows}=require('./marked-convex-gram-span.cjs');
function diameterMixedGram(n,edges,K=9){
 const id=Array.from({length:n},()=>Array(n).fill(-1));let off=0;
 for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)id[a][b]=id[b][a]=off++;
 const form=Array.from({length:edges.length},()=>[]),forms=[];
 for(let i=0;i<edges.length;i++)for(let j=i+1;j<edges.length;j++){
  const [a,b]=edges[i],[c,d]=edges[j],v=new Map();
  for(const [e,t]of[[id[b][c],1],[id[a][d],1],[id[b][d],-1],[id[a][c],-1]])if(e>=0)v.set(e,(v.get(e)||0)+t);
  form[i][j]=form[j][i]=forms.length;forms.push([...v].filter(x=>x[1]));
 }
 const blocks=[];for(let a=0;a<edges.length;a++)for(let b=a+1;b<edges.length;b++)for(let c=b+1;c<edges.length;c++)for(let d=c+1;d<edges.length;d++)blocks.push([a,b,c,d]);
 const triples=[];for(let a=0;a<K;a++)for(let b=a;b<K;b++)for(let c=b;c<K;c++)triples.push([a,b,c]);
 const positions=Array.from({length:K},()=>Array.from({length:K},()=>[]));
 triples.forEach(([a,b,c],i)=>{for(const p of [[a,b,c],[a,c,b],[b,a,c],[b,c,a],[c,a,b],[c,b,a]])positions[p[0]][p[1]][p[2]]=i;});
 const permutations=[[0,1,2,1],[1,2,0,1],[2,0,1,1],[0,2,1,-1],[2,1,0,-1],[1,0,2,-1]],cache=new Map(),diagonal=Array(K).fill(2);
 function check(vectors){
  const key=vectors.map(v=>v.join(',')).join('|');if(cache.has(key))return cache.get(key);
  const M=Array.from({length:4},()=>Array(4));let q=0;for(let a=0;a<4;a++){M[a][a]=diagonal;for(let b=a+1;b<4;b++)M[a][b]=M[b][a]=vectors[q++];}
  const rows=[],products=new Map();
  function product(A,B,C){const tag=[A.join(','),B.join(','),C.join(',')].sort().join('|');if(products.has(tag))return products.get(tag);
   const row=new Int16Array(triples.length);for(let a=0;a<K;a++)if(A[a])for(let b=0;b<K;b++)if(B[b])for(let c=0;c<K;c++)if(C[c])row[positions[a][b][c]]+=A[a]*B[b]*C[c];products.set(tag,row);return row;
  }
  for(let omitA=0;omitA<4;omitA++)for(let omitB=0;omitB<=omitA;omitB++){
   const A=[0,1,2,3].filter(x=>x!==omitA),B=[0,1,2,3].filter(x=>x!==omitB),row=Array(triples.length).fill(0);
   for(const [i,j,k,sign]of permutations){const p=product(M[A[0]][B[i]],M[A[1]][B[j]],M[A[2]][B[k]]);for(let t=0;t<p.length;t++)row[t]+=sign*p[t];}
   if(row.some(Boolean))rows.push(row);
  }
  const ok=positiveCubicRows(rows);if(cache.size<100000)cache.set(key,ok);return ok;
 }
 return dom=>{
  const v=forms.map(row=>{if(row.some(([e])=>dom[e]&(dom[e]-1)))return null;
   const a=Array(K).fill(0);for(const [e,c]of row){const rank=32-Math.clz32(dom[e]);for(let j=0;j<rank;j++)a[j]+=c;}return a;
  });
  for(const group of blocks){const run=[];let complete=true;for(let a=0;a<4&&complete;a++)for(let b=a+1;b<4;b++){const row=v[form[group[a]][group[b]]];if(!row){complete=false;break;}run.push(row);}if(complete&&!check(run))return false;}
  return true;
 };
}
module.exports={diameterMixedGram};
