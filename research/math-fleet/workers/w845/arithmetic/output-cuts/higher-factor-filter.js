"use strict";
const {ghost}=require("./first-row-ghost");
// Pair IDs use the exact eleven-bit suffix encoding in the C142 input.
function buildCases(packet,inventory,p=1000003){
 const outs=new Map(packet.suffixes.map(z=>[z.id,ghost(packet.base_output.concat(z.c132to142),p)])),all=[];
 for(const group of packet.groups)for(const code of group.words){
   const suffix=(code%2048).toString(2).padStart(11,"0").replaceAll("0","+").replaceAll("1","-");
   const raw=inventory[Math.floor(code/2048)]+suffix;
   const g=ghost([1,...Array.from(raw,c=>c==="+"?1:-1)],p);
   for(const id of group.ids)all.push({id,code,res:outs.get(id).map((v,n)=>(v-g[n]+p)%p)});
 }
 return all;
}
function isolatedSites(k,N){
 const result=[];
 for(let j=1;j*k<=N;++j){
   let alone=true;
   for(let l=2;l<=9;++l)if(l!==k&&j*k%l===0){alone=false;break;}
   if(alone)result.push(j);
 }
 return result;
}
// Mark every target key supported by a raw k-word. A branch is skipped
// once all signature keys below its node have concrete witnesses.
function filterRow(cases,k,N,heldWords,cap=Infinity,p=1000003){
 const sites=isolatedSites(k,N),J=sites[sites.length-1],piv=new Set(sites);
 const trie=[{a:new Map(),todo:0}],keyOf=r=>sites.map(j=>r.res[j*k]).join(",");
 const keys=new Map();
 for(const r of cases){
   const key=keyOf(r);if(keys.has(key))continue;
   let node=0;trie[node].todo++;
   for(const value of sites.map(j=>r.res[j*k])){
     if(!trie[node].a.has(value)){trie[node].a.set(value,trie.length);trie.push({a:new Map(),todo:0});}
     node=trie[node].a.get(value);trie[node].todo++;
   }
   trie[node].key=key;keys.set(key,null);
 }
 const a=[1],u=[0],path=[0];
 let visited=0,complete=true;
 function rec(j,node,held){
   if(!trie[node].todo)return;
   if(++visited>cap){complete=false;return;}
   let drift=0;for(let i=1;i<j;++i)drift-=a[i]*u[j-i];
   for(const sign of (held[j-1]?[held[j-1]==="+"?1:-1]:[1,-1])){
     const t=((drift+j*sign)%p+p)%p;a[j]=sign;u[j]=t;
     const next=piv.has(j)?trie[node].a.get((k*t)%p):node;
     if(next===undefined||trie[next].todo===0)continue;
     if(next!==node)path.push(next);
     if(j===J){const key=trie[next].key;
       keys.set(key,a.slice(1,J+1).map(x=>x===1?"+":"-").join(""));
       for(const id of path)--trie[id].todo;
     } else rec(j+1,next,held);
     if(next!==node)path.pop();
     if(!complete||!trie[node].todo)return;
   }
 }
 for(const held of heldWords){rec(1,0,held);if(!complete||!trie[0].todo)break;}
 const positive=[],uncertain=[];
 for(const r of cases){const key=keyOf(r);(keys.get(key)?positive:uncertain).push([r.id,r.code]);}
 return {k,N,p,sites,heldWords,visited,complete,numberOfKeys:keys.size,
    keys:[...keys],positive,uncertain};
}
module.exports={buildCases,filterRow,isolatedSites};
