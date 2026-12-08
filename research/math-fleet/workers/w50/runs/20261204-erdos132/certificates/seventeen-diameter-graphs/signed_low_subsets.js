"use strict";
function lowWordFilter(wordsBySize){
 const banks=new Map(),plans=new Map(),counts=Array.from({length:256},(_,v)=>{let n=0;for(;v;v&=v-1)n++;return n;});
 function layout(n){
   const id=Array.from({length:n},()=>Array(n));let e=0;for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)id[a][b]=id[b][a]=e++;
   return id;
 }
 function normalized(word,order,radix){
   const labels=Array(9).fill(-1);let next=0,key=0;for(const i of order){const v=word[i];if(labels[v]<0){labels[v]=next++;if(next>radix)return -1;}key=key*radix+labels[v];}return key;
 }
 for(const [n,radix,words] of wordsBySize){
   const id=layout(n),perms=[];
   function visit(p,mask){if(p.length===n){const q=[];for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)q.push(id[p[a]][p[b]]);perms.push(q);return;}
     for(let a=0;a<n;a++)if(!(mask&(1<<a))){p.push(a);visit(p,mask|(1<<a));p.pop();}}
   visit([],0);const yes=new Set();for(const w of words)for(const p of perms){const code=normalized(w,p,radix);if(code>=0)yes.add(code);}
   banks.set(n,{radix,yes,order:perms[0]});
 }
 return function wrap(base,cap=32,orders=[5,6]){
  const cache=new Map();
  return function grade(arg){
   let pinSets=plans.get(arg.m);if(!pinSets){
     pinSets=[];const m=arg.m,id=layout(m);for(let mask=1;mask<1<<m;mask++){const V=[];for(let i=0;i<m;i++)if(mask&(1<<i))V.push(i);
       if(!banks.has(V.length))continue;const e=[];for(let i=0;i<V.length;i++)for(let j=i+1;j<V.length;j++)e.push(id[V[i]][V[j]]);
       pinSets.push({n:V.length,e});}
     plans.set(m,pinSets);
   }
   let seed=arg.seed;
   for(;;){
     const out=base({...arg,seed});if(!out.ok)return out;
     const ds=out.domains.slice();let change=false;
     for(const {n,e} of pinSets){
       if(!orders.includes(n))continue;const known=new Set();let ways=1;
       for(const i of e){ways*=counts[ds[i]];if(ways>cap)break;if((ds[i]&(ds[i]-1))===0)known.add(ds[i]);}
       const {radix,yes,order}=banks.get(n);if(ways>cap||known.size>radix)continue;
       const masks=e.map(i=>ds[i]),key=n+"/"+masks.join(",");let support=cache.get(key);
       if(!support){
         support=e.map(()=>0);const word=[],selected=[];
         function extend(j){
           if(j===e.length){const code=normalized(word,order,radix);if(code<0||yes.has(code))for(let t=0;t<e.length;t++)support[t]|=selected[t];return;}
           for(let b=masks[j];b;b&=b-1){const v=b&-b;selected[j]=v;word[j]=32-Math.clz32(v);extend(j+1);}
         }extend(0);if(cache.size<100000)cache.set(key,support);
       }
       if(!support[0])return {ok:false,rule:"signed-"+n+"-site"};
       for(let j=0;j<e.length;j++)if(ds[e[j]]!==support[j]){change=true;ds[e[j]]=support[j];}
     }
     if(!change)return out;seed=ds;
   }
  };
 };
}
function orientedAreaProducts(m){
 const index=Array.from({length:m},()=>Array(m).fill(-1));let pos=0;
 for(let i=0;i<m;i++)for(let j=i+1;j<m;j++)index[i][j]=index[j][i]=pos++;
 const tris=[];for(let a=0;a<m;a++)for(let b=a+1;b<m;b++)for(let c=b+1;c<m;c++)tris.push([a,b,c]);
 const layouts=[];
 for(let i=0;i<tris.length;i++)for(let j=i+1;j<tris.length;j++){
   const x=tris[i],y=tris[j],common=x.filter(v=>y.includes(v)).length;if(common>=2)continue;
   let edges=[];for(const a of x)for(const b of y)edges.push(index[a][b]);
   layouts.push(edges);
 }
 const cache=new Map();
 function areaPositive(g){
   const forms=[[3,1,4,0],[3,2,5,0],[6,1,7,0],[6,2,8,0]].map(([a,b,c,d])=>Array.from({length:8},(_,i)=>+(g[a]>i)+(g[b]>i)-(g[c]>i)-(g[d]>i)));
   const [A,B,C,D]=forms;for(let i=0;i<8;i++)for(let j=i;j<8;j++){
     const w=A[i]*D[j]-B[i]*C[j]+(i===j?0:A[j]*D[i]-B[j]*C[i]);if(w>0)return true;
   }return false;
 }
 return function test(domains){
   const rank=domains.map(v=>v&(v-1)?-1:32-Math.clz32(v));
   for(const p of layouts){
     let key=0,complete=true;for(const e of p){const r=e<0?0:rank[e];if(r<0){complete=false;break;}key=key*9+r;}if(!complete)continue;
     let admissible=cache.get(key);if(admissible===undefined){admissible=areaPositive(p.map(e=>e<0?0:rank[e]));if(cache.size<500000)cache.set(key,admissible);}
     if(!admissible)return 'oriented-area-product';
   }
   return null;
 };
}
function fiveAreaCensus(labels,table){
 const pairs=[],id=Array.from({length:5},()=>Array(5));for(let a=0;a<5;a++)for(let b=a+1;b<5;b++){id[a][b]=id[b][a]=pairs.length;pairs.push([a,b]);}
 const quarters=[];for(let omitted=0;omitted<5;omitted++){const [a,b,c,d]=[0,1,2,3,4].filter(x=>x!==omitted);quarters.push([id[a][b],id[a][c],id[a][d],id[b][c],id[b][d],id[c][d]]);}
 const yes=new Uint8Array(262144);for(let i=0;i<table.length;i++){const k=parseInt(table[i],16);for(let j=0;j<4;j++)yes[4*i+j]=(k>>j)&1;}
 const area=arguments[2]||orientedAreaProducts(5),word=Array(10).fill(0),ranks=Array(10),domains=Array(10);let admitted=0,excluded=0,first=null;
 for(let ix=0;ix<4**10;ix++){
   let used=0;for(let k=0;k<10;k++){const v=(ix>>(2*k))&3;used|=1<<v;ranks[k]=labels[v];domains[k]=1<<(labels[v]-1);}
   if(used!==15)continue;
   if(quarters.some(Q=>{let z=0;for(let j=0;j<6;j++)z|=(ranks[Q[j]]-1)<<(3*j);return !yes[z];}))continue;
   admitted++;if(area(domains)){excluded++;if(!first)first=[...ranks];}
 }
 return {labels,admitted,excluded,first};
}
module.exports={lowWordFilter,orientedAreaProducts,fiveAreaCensus};
if(require.main===module){
  const fs=require("node:fs");
  const bank=JSON.parse(fs.readFileSync("../../checks/six-distance-facets/seven-anchor-word-banks.json","utf8"));
  const bits=fs.readFileSync("thirteen-absolute-quartets.hex","utf8").trim();
  const grade=lowWordFilter([[5,5,bank.five],[6,4,bank.six]])(s=>({ok:true,domains:s.seed}),1,[5]);
  const rows=[[1,3,5,7],[2,4,6,8],[1,2,3,4],[5,6,7,8]].map(labels=>fiveAreaCensus(labels,bits,domains=>!grade({m:5,seed:domains}).ok));
  if(JSON.stringify(rows)!==JSON.stringify(JSON.parse(fs.readFileSync("five-site-extra-exclusions.json","utf8"))))throw Error("signed census mismatch");
  console.log(JSON.stringify(rows));
}
