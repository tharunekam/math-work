'use strict';
const {lattice}=require('./physical.cjs');
function independentInverse(words){
 const table=lattice(15),cases=[];let checkedPairs=0,uniqueOld=0;
 for(const [id,s]of words.entries()){
   const arr=Uint8Array.from(s,Number),V=Array.from({length:15},(_,i)=>i),at=(...a)=>table.index[a.reduce((m,v)=>m|1<<v,0)],edge=(i,j,k)=>arr[at(i,j,k)],d=new Uint8Array(15);
   for(let p=0;p<arr.length;p++)if(arr[p])for(const v of table.points[p])d[v]++;
   if(![53,56].every(v=>[d[0],d[1]].includes(v)))continue;
   const x=d[0]===53?0:1;for(let i=2;i<15;i++)for(let j=i+1;j<15;j++)if(!edge(x,i,j)){
     checkedPairs++;const blockers=V.filter(v=>![x,i,j].includes(v)&&edge(v,i,j)&&edge(v,x,i)&&edge(v,x,j));
     if(blockers.length!==1||blockers[0]<2)continue;uniqueOld++;
     const k=blockers[0];if(d.some((n,b)=>n+Number(b===x)-Number(b===k)<54))continue;
     const t=[i,j,k].sort((a,b)=>a-b),w=arr.slice();w[at(...t)]=0;w[at(x,i,j)]=1;
     for(let a=0;a<15;a++)for(let b=a+1;b<15;b++)for(let c=b+1;c<15;c++)for(let f=c+1;f<15;f++)if([[a,b,c],[a,b,f],[a,c,f],[b,c,f]].every(l=>w[at(...l)]))throw Error('unblocked tetrahedron');
     cases.push([id,x,t,k,w.join('')]);
   }
 }
 return {checkedPairs,uniqueOld,cases};
}
module.exports={independentInverse};
