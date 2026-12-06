"use strict";
const {ghost}=require("./output-ghost");
function test(space,inventory,{cap=20000000,p=1000003,maxDimension=17}={}){
 const N=space.N,B=inventory[0].length,dim=space.outputDimension;
 if(dim>maxDimension||dim>24)throw Error("target list too large");
 const root={next:new Map()},sites=Array.from({length:N+1},(_,n)=>n>B&&[2,3,5,7].every(k=>n%k));
 const groups=new Map();let ordinal=-1;const seen=new Set();let leaves=0,nodes=1;
 for(let i=0;i<2**dim;i++){
  const t=ghost(space.target(i),p);let node=root;
  for(let n=B+1;n<=N;n++)if(sites[n]){
   if(!node.next.has(t[n])){node.next.set(t[n],{next:new Map()});nodes++;}
   node=node.next.get(t[n]);
  }
  if(!node.models){node.models=[];leaves++;}node.models.push(i);
 }
 let visits=0,liveWords=0,capped=false,last=0;
 function walk(n,node,a,u){
  if(++visits>cap){capped=true;return;}
  let w=0;for(let j=1;j<n;j++)w-=a[j]*u[n-j];w%=p;
  for(const sign of [1,-1]){
   const g=(w+n*sign+2*p)%p,next=sites[n]?node.next.get(g):node;
   if(!next)continue;last=Math.max(last,n);a[n]=sign;u[n]=g;
   if(n===N){liveWords++;const key=next.models.join(',');if(!groups.has(key))groups.set(key,[]);let suffix=0;for(let i=B+1;i<=N;i++)suffix=2*suffix+(a[i]<0?1:0);groups.get(key).push(ordinal*2**(N-B)+suffix);for(const id of next.models)seen.add(id);}
   else walk(n+1,next,a,u);
   if(capped)return;
  }
 }
 for(const word of inventory){
  ++ordinal;const a=[1,...Array.from(word,x=>x==="+"?1:-1)],u=ghost(a,p);
  walk(B+1,root,a,u);if(capped)break;
 }
 return {N,B,dim,modelCount:2**dim,trieNodes:nodes,leaves,visited:visits,complete:!capped,groups:[...groups].map(([ids,words])=>({ids:ids.split(',').map(Number),words})),last,liveWords,liveModels:[...seen].sort((a,b)=>a-b)};
}
module.exports={test};