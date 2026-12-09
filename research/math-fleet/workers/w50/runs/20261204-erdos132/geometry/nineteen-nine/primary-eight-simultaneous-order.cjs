'use strict';
const {graphOrbits,coverAtMost}=require('./diameter-blocks.cjs');
const pop=x=>{let k=0;for(;x;x&=x-1)k++;return k;};
function setup(excluded=[197]){
 const graphs=graphOrbits(10,8,10).map((e,i)=>({i,e})).filter(v=>!excluded.includes(v.i)&&coverAtMost(v.e,5)&&!coverAtMost(v.e,4)).map(({i,e})=>{let a=Array(10).fill(0);for(const [j,k]of e){a[j]|=1<<k;a[k]|=1<<j;} return {i,a,deg:a.map(pop)};});
 function allOrders(g,labels){const n=g.length,deg=g.map(pop),out=new Map();for(const h of graphs){
  if(deg.slice().sort().join()!==h.deg.slice().sort().join())continue;
  const options=deg.map(d=>h.deg.flatMap((v,j)=>v===d?[j]:[])),seq=Array.from({length:n},(_,j)=>j).sort((a,b)=>options[a].length-options[b].length||deg[b]-deg[a]),m=[];
  function run(k,used){if(k===n){const ord=Array(n);m.forEach((v,j)=>{ord[v]=labels[j];});let i=ord.indexOf(Math.min(...labels));const rotation=ord.slice(i).concat(ord.slice(0,i));out.set(rotation.join(','),rotation);return;}
   const a=seq[k];for(const b of options[a])if(!(used>>b&1)&&seq.slice(0,k).every(z=>((g[a]>>z)&1)===((h.a[b]>>m[z])&1))){m[a]=b;run(k+1,used|(1<<b));}}
  run(0,0);
 }return [...out.values()];}
 function tripleData(order){const v=[];for(let i=0;i<order.length;i++)for(let j=i+1;j<order.length;j++)for(let k=j+1;k<order.length;k++){
  const a=order[i],b=order[j],c=order[k],sign=((a>b)+(a>c)+(b>c))%2;const [u,w,z]=[a,b,c].sort((l,r)=>l-r);v.push([361*u+19*w+z,sign]);}return v;}
 function classify(H,P,q,gap,forest=[[0,1]],settings={}){const adj=Array(19).fill(0),add=(a,b)=>{adj[a]|=1<<b;adj[b]|=1<<a;};
  for(let j=0;j<q.H.length;j++)if(H>>j&1){const e=q.H[j];add(31-Math.clz32(e&-e),31-Math.clz32(e));}
  for(let j=0;j<P.length;j++)for(let a=0;a<8;a++)if(P[j]>>a&1)add(a,j+8);for(const [i,j]of forest)add(i+8,j+8);
  const outer=[];for(let j=0;j<8;j++){outer.push(j);if(j===gap)outer.push(8);if(j===(gap+4)%8)outer.push(9);}
  let known=new Map(tripleData(settings.outer||outer)),orients=[];let fullCheck=()=>true,rank=null;const chosen=[],original=new Map(),rejections={};
  if(settings.ranks){const L=[];for(let i=0;i<19;i++)for(let j=i+1;j<19;j++)if(adj[i]>>j&1)L.push([i,j]);rank=require('./primary-eight-common-ranks.cjs').make(19,settings.ranks,L);}
  if(settings.diameters){const L=[];for(let i=0;i<19;i++)for(let j=i+1;j<19;j++)if(adj[i]>>j&1)L.push([i,j]);fullCheck=require('./projective-orientation-check.cjs').system(19,settings.diameters,L).check;}

  for(const t of q.signed){const B=t|524032,A=Array.from({length:19},(_,j)=>j).filter(j=>(B>>j&1)&&(adj[j]&B));
   if(A.length!==10)return {ok:false,reason:'endpoint-number'};const g=A.map(a=>A.reduce((x,b,j)=>x|((adj[a]>>b&1)<<j),0));
   const options=allOrders(g,A).map(o=>{const d=tripleData(o);original.set(d,o);return d;}).filter(z=>z.every(([j,v])=>!known.has(j)||known.get(j)===v));orients.push({t,options});
   if(!options.length)return {ok:false,reason:'induced-convex-order',t};
  }
  orients.sort((a,b)=>a.options.length-b.options.length);let nodes=0;
  function solve(k){nodes++;if(k===orients.length){if(rank){const r=rank.propagate(chosen);if(r.ok&&settings.terminal&&!settings.terminal(r,chosen,known))return false;if(!r.ok){rejections[r.rule]=(rejections[r.rule]||0)+1;return false;}}return fullCheck(known);}for(const v of orients[k].options){if(v.some(([j,t])=>known.has(j)&&known.get(j)!==t))continue;
   const keys=[];for(const [j,t]of v)if(!known.has(j)){known.set(j,t);keys.push(j);}chosen.push(original.get(v));if(solve(k+1))return true;chosen.pop();for(const j of keys)known.delete(j);}
   return false;}let ok=solve(0);return {ok,reason:ok?'consistent':'simultaneous-order',nodes,rejections,optionCounts:orients.map(x=>x.options.length)};
 }return {classify};
}
module.exports={setup};
