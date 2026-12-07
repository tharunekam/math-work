"use strict";
function assert(ok,msg){if(!ok)throw new Error(msg)}
function exactSpectrum(K,labels,stats){
 const allowed=new Set(labels), endpoints=labels.flatMap((s,k)=>[[k,0],[k,s]]);
 const initial=labels.map((_,i)=>[i,0]);
 const tabu=new Set();
 function model(layout){
   const canonical=new Map(), slots=[], comps=[];
   for(const [k,delta] of endpoints){
     const [c,o]=layout[k],v=o+delta,key=c+","+v;
     if(canonical.has(key))continue;
     canonical.set(key,slots.length);
     slots.push({c,v,k,delta});
     if(!comps[c])comps[c]=[];
     comps[c].push(v);
   }
   for(const ys of comps)if(ys){
     for(let j=0;j<ys.length;j++)for(let i=0;i<j;i++){
       const d=Math.abs(ys[i]-ys[j]);
       if(d<=K&&!allowed.has(d))return {impossible:true};
     }
   }
   return {slots};
 }
 function align(L,a,b){
   const [p,u]=L[a.k],[q,v]=L[b.k], d=u+a.delta-v-b.delta;
   if(p===q)return d===0?L:null;
   const moved=L.map(([c,w])=>c===q?[p,w+d]:[c,w]);
   return moved;
 }
 function solve(raw){
   const baseline=new Map(), names=new Map();
   const L=raw.map(([c,v],i)=>{
     if(!baseline.has(c)){baseline.set(c,v);names.set(c,i);}
     return [names.get(c),v-baseline.get(c)];
   });
   const key=L.map(e=>e.join(",")).join(";");
   if(tabu.has(key))return false;
   tabu.add(key);stats.states++;
   const {slots,impossible}=model(L);if(impossible)return false;
   const sums=new Map();
   for(let k=0;k<slots.length;k++)for(let j=0;j<=k;j++)for(let i=0;i<=j;i++){
     const row=[slots[i],slots[j],slots[k]];
     const uniqueKey=row.map(t=>t.c).sort((a,b)=>a-b).join(",")+";"+row.reduce((n,t)=>n+t.v,0);
     if(!sums.has(uniqueKey)){sums.set(uniqueKey,row);continue;}
     const prior=sums.get(uniqueKey);
     // A valid original row must realize one of the six multiset permutations.
     for(const p of [[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]]){
       let B=L;
       for(let r=0;r<3&&B;r++)B=align(B,prior[r],row[p[r]]);
       if(B&&B!==L&&solve(B))return true;
     }
     return false;
   }
   return true;
 }
 return solve(initial);
}
function search(K){
 const floor5=Math.floor(((K+1)**2+2)/5);
 const classes=[1,2].map(a=>Array.from({length:K},(_,i)=>i+1).filter(x=>x%5===a||x%5===5-a));
 let best=floor5,winning=[],stats={tested:0,states:0};
 function dfs(i,S,w,even){
   if(w+(K-i+1)*(K-i+2)/2<best)return;
   if(i>K){
     if(!even||w<best)return;
     stats.tested++;
     if(!exactSpectrum(K,S,stats))return;
     if(w>best){best=w;winning=[]}
     winning.push(S.slice());return;
   }
   if(i%2!==0||!S.includes(i/2)){
     S.push(i);dfs(i+1,S,w+K+1-i,even||i%2===0);S.pop();
   }
   dfs(i+1,S,w,even);
 }
 dfs(1,[],0,false);
 const only5=winning.every(s=>classes.some(c=>c.length===s.length&&c.every((v,i)=>v===s[i])));
 return {K,best,predicted:floor5,only5,extremizers:winning.length,examples:winning.slice(0,3),...stats};
}
function main(lo=3,hi=25){return Array.from({length:hi-lo+1},(_,j)=>search(lo+j))}

const [lo,hi]=process.argv.slice(2).map(Number);
console.log(JSON.stringify(main(lo,hi),null,2));
