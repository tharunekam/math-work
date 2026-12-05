#!/usr/bin/env node
import fs from "node:fs";
function hillGeometry(){
 const tris=new Set(['134','136','145','235','246','125','126','234','356','456']),V=729;
 const tern=x=>Array.from({length:6},(_,i)=>Math.floor(x/3**(5-i))%3),encode=a=>a.reduce((k,x)=>3*k+x,0);
 const digits=Array.from({length:V},(_,i)=>tern(i)),neg=digits.map(a=>encode(a.map(x=>(3-x)%3))),rep=x=>Math.min(x,neg[x]);
 const add=(a,b)=>encode(digits[a].map((x,i)=>(x+digits[b][i])%3));
 const pg=Array.from({length:728},(_,i)=>i+1).filter(x=>x===rep(x)),cap=pg.filter(x=>{const s=digits[x].flatMap((c,i)=>c?[i+1]:[]);return s.length===6?digits[x].filter(x=>x===2).length%2===0:s.length===3&&tris.has(s.join(''));});
 if(cap.length!==56)throw Error('Wrong Hill representation');
 const ix=new Map(cap.map((x,i)=>[x,i])),E=pg.filter(x=>!ix.has(x)),edges=new Map(E.map(x=>[x,[]]));
 for(let j=0;j<56;j++)for(let i=0;i<j;i++)for(const q of [rep(add(cap[i],cap[j])),rep(add(cap[i],neg[cap[j]]))]){if(!edges.has(q))throw Error('Dependence');edges.get(q).push([i,j]);}
 if(E.length!==308||E.some(q=>edges.get(q).length!==10))throw Error('Incorrect secants');
 const parent=Array.from({length:V},(_,i)=>i),root=i=>parent[i]===i?i:parent[i]=root(parent[i]),join=(a,b)=>{parent[root(a)]=root(b);};
 const sign=[],perm=[];for(let b=0;b<32;b++){const v=Array.from({length:6},(_,i)=>(b>>i)&1);if(v.reduce((a,b)=>a+b)%2===0)sign.push(v);}
 function permute(P,rem){if(!rem.length){if([...tris].every(s=>tris.has([...s].map(n=>P[+n-1]+1).sort().join(''))))perm.push(P);return;}for(const c of rem)permute([...P,c],rem.filter(x=>x!==c));}permute([],[0,1,2,3,4,5]);
 for(const permute of perm){const f=a=>rep(encode(permute.map(i=>digits[a][i])));if(!cap.every(x=>ix.has(f(x))))throw Error('Invalid permutation');for(const x of E)join(x,f(x));}
 for(const s of sign){const f=a=>rep(encode(s.map((v,i)=>v?(3-digits[a][i])%3:digits[a][i])));if(!cap.every(x=>ix.has(f(x))))throw Error('Invalid sign');for(const x of E)join(x,f(x));}
 const cls=new Map;for(const q of E){const r=root(q);if(!cls.has(r))cls.set(r,[]);cls.get(r).push(q);}
 return {pg,cap,E,edges,classes:[...cls.values()].map(x=>x.sort((a,b)=>a-b)).sort((a,b)=>a[0]-b[0]),signed_permutations:sign.length*perm.length};
}


function exteriorCache(G){const edges=G.E.map(q=>G.edges.get(q)),keys=new Map(G.E.map((x,i)=>[x,i])),L=new Uint16Array(G.E.length*7*256);for(let i=0;i<edges.length;i++){const inc=new Uint16Array(56);for(const [j,[a,b]]of edges[i].entries()){inc[a]|=1<<j;inc[b]|=1<<j;}for(let k=0;k<7;k++){const off=(i*7+k)*256;for(let u=1;u<256;u++)L[off+u]=L[off+(u&(u-1))]|inc[8*k+31-Math.clz32(u&-u)];}}
 const hit=(i,l,h)=>{let p=i*1792;return L[p+(l&255)]|L[p+256+((l>>>8)&255)]|L[p+512+((l>>>16)&255)]|L[p+768+(l>>>24)]|L[p+1024+(h&255)]|L[p+1280+((h>>>8)&255)]|L[p+1536+((h>>>16)&255)];};return {edges,keys,hit};}
function checkDouble21(G,cache){const roots=[];for(const cl of G.classes){const q=cl[0],edges=cache.edges[cache.keys.get(q)],w=new Uint8Array(56),count={},best={},maximum=[];let tested=0,trials=0;function rec(k,lo,hi){if(k<10){const [x,y]=edges[k];for(let a=0;a<=2;a++){const b=2-a;w[x]=a;w[y]=b;rec(k+1,lo|(a&&x<32?1<<x:0)|(b&&y<32?1<<y:0),hi|(a&&x>=32?1<<(x-32):0)|(b&&y>=32?1<<(y-32):0));}w[x]=w[y]=0;return;}
const gain=new Uint16Array(56);let base=0;for(let i=0;i<G.E.length;i++){const miss=1023^cache.hit(i,lo,hi);if(miss){if((miss&(miss-1))===0){const [x,y]=cache.edges[i][31-Math.clz32(miss)];gain[x]++;gain[y]++;}continue;}base++;let bad=0,weak=null;for(const p of cache.edges[i]){if(w[p[0]]+w[p[1]]===1){bad++;weak=p;if(bad===2)break;}}if(!bad)base++;else if(bad===1){gain[weak[0]]++;gain[weak[1]]++;}}
let high=0;for(let i=0;i<56;i++)if(w[i]<2){const t=base+gain[i];count[t]=(count[t]||0)+1;tested++;high=Math.max(high,t);if(t>=21&&maximum.length<10)maximum.push({last:G.cap[i],footprint:[...w],capacity:t});}best[high]=(best[high]||0)+1;trials++;}rec(0,0,0);roots.push({first_double:q,orbit:cl.length,exact_initial_distributions:trials,all_augmented_footprints:tested,capacity_after_one_more_deficit:count,maximum_by_initial_footprint:best,examples_reaching_21:maximum});}return {distance:21,roots};}
const G=hillGeometry(),res=checkDouble21(G,exteriorCache(G));fs.writeFileSync(process.argv[2],JSON.stringify(res)+"\n");console.log(JSON.stringify(res.roots.map(x=>x.maximum_by_initial_footprint)));
