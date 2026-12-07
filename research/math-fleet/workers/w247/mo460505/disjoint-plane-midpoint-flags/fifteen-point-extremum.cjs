'use strict';
const assert=require('node:assert/strict');
const {models}=require('./pasch-cone-fillings.cjs');

function localMaxima(){
 const g={};
 for(const M of models)for(let root=0;root<13;root++)for(let S=1;S<8192;S++)if(S&(1<<root)){
   const size=S.toString(2).replace(/0/g,'').length;
   if(size>8)continue;
   const lines=M.lines.filter(L=>L.every(x=>S&(1<<x))), f=lines.filter(L=>L.includes(root)).length;
   const s=size-1-2*f, key=f+','+s;
   g[key]=Math.max(g[key]??0,lines.length-f);
 }
 return g;
}

// At a point of internal degree r there are r full rays and 14-2r singleton rays.
// Distinguish one full ray. The remaining eight or fewer labels fit in a bitset.
function partitionsAtRay(r,g,n=15){
 const singles=n-1-2*r, types=[...Array(r-1).fill(1),...Array(singles).fill(0)],v=types.length;
 const edge=Array.from({length:v},()=>Array(v).fill(0));
 let index=0;
 for(let i=0;i<v;i++)for(let j=0;j<i;j++)edge[i][j]=edge[j][i]=1<<index++;
 const allEdges=(1<<index)-1, group=[];
 for(let S=0;S<1<<v;S++){
   const labels=types.map((_,i)=>i).filter(i=>S&1<<i),full=labels.reduce((n,i)=>n+types[i],0);
   let edges=0;
   for(const [k,i] of labels.entries())for(const j of labels.slice(0,k))edges|=edge[i][j];
   group[S]={size:labels.length,full,edges};
 }
 const memo=new Map();
 function maximum(G){
   if(!G)return 0;
   if(memo.has(G))return memo.get(G);
   let vertex=-1,least=v+1,neighbors=0,incident=0;
   for(let i=0;i<v;i++){
     let N=0,I=0;
     for(let j=0;j<v;j++)if(G&edge[i][j]){N|=1<<j;I|=edge[i][j];}
     if(N&&group[N].size<least){least=group[N].size;vertex=i;neighbors=N;incident=I;}
   }
   let best=0;
   function split(N,unused,value){
     if(!N){best=Math.max(best,value+maximum(unused));return;}
     const pivot=N&-N;
     for(let T=N;T;T=(T-1)&N)if(T&pivot){
       const x=group[T];
       if((G&x.edges)!==x.edges)continue;
       const full=x.full+types[vertex],single=x.size+1-full,t=g[full+','+single];
       if(t!==undefined)split(N^T,unused&~x.edges,value+t);
     }
   }
   split(neighbors,G&~incident,0);memo.set(G,best);return best;
 }
 const options={};
 function first(N,parts){
   if(!N){
     const key=parts.map(T=>group[T].full+'.'+(group[T].size-group[T].full)).sort().join(',');
     if(Object.hasOwn(options,key))return;
     let G=allEdges,w=0;
     for(const T of parts){const x=group[T];G&=~x.edges;w+=g[(1+x.full)+','+(x.size-x.full)];}
     options[key]=w+maximum(G);return;
   }
   const pivot=N&-N;
   for(let T=N;T;T=(T-1)&N)if(T&pivot){
     const x=group[T];
     if(g[(1+x.full)+','+(x.size-x.full)]!==undefined)first(N^T,[...parts,T]);
   }
 }
 first((1<<v)-1,[]);
 return {value:Math.max(...Object.values(options)),categories:Object.keys(options).length,states:memo.size,options};
}

function verify(){
 const g=localMaxima(),a=partitionsAtRay(5,g),b=partitionsAtRay(6,g),c=partitionsAtRay(7,g);
 assert.deepEqual([a.value,b.value,c.value],[20,16,14]);
 const best=Object.fromEntries(Object.entries(a.options).filter(([k,v])=>v>=19));
 assert.deepEqual(best,{'1.1,1.1,1.1,1.1':20,'0.2,1.1,1.1,2.0':20,'0.1,0.1,1.1,1.1,2.0':19});
 assert.deepEqual([a.categories,a.states],[54,22468]);
 return {nonrootMaximaByDegree:{5:a.value,6:b.value,7:c.value},relevantPartitions:best,
  completeRayCategories:a.categories,memoStates:a.states,sharpFifteenPointBoundWithoutAPlane:23};
}
if(require.main===module)console.log(JSON.stringify(verify(),null,2));
module.exports={localMaxima,partitionsAtRay,verify};
