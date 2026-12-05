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

function minTwoMatchings(a,b,weight){const N=56,adj=Array.from({length:N},()=>new Map);for(const [matrix,w]of [[a,2],[b,weight]])for(const [x,y]of matrix){const t=Math.max(w,adj[x].get(y)||0);adj[x].set(y,t);adj[y].set(x,t);}const used=new Uint8Array(N);let total=0;const starts=Array.from({length:N},(_,i)=>i).sort((i,j)=>adj[i].size-adj[j].size);for(const first of starts){if(used[first]||!adj[first].size)continue;let curr=first,previous=-1,closed=false;const vertices=[],edges=[];while(!used[curr]){used[curr]=1;vertices.push(curr);const e=[...adj[curr]].find(([x])=>x!==previous);if(!e)break;const [next,w]=e;edges.push(w);if(used[next]){if(next!==first)throw Error('Bad matching component');closed=true;break;}previous=curr;curr=next;}
let best=1000;for(let h0=0;h0<=2;h0++){let cost=[1000,1000,1000];cost[h0]=h0;for(let j=1;j<vertices.length;j++){const z=[1000,1000,1000];for(let s=0;s<=2;s++)for(let t=0;t<=2;t++)if(s+t>=edges[j-1])z[t]=Math.min(z[t],cost[s]+t);cost=z;}for(let t=0;t<3;t++)if(!closed||t+h0>=edges.at(-1))best=Math.min(best,cost[t]);}total+=best;}return total;}
function double22(G,cache,pairMin){const roots=[];for(const spec of pairMin){const q=spec.qmin||spec.q;const maxPaths={};let best=2,witness=null,footprints=0;const permitted=spec.values.filter(x=>x[1]<=22).map(x=>cache.keys.get(x[0]));if(spec.values.some(x=>x[2]<=22))throw Error('Second double requires new logic');if(!permitted.length){roots.push({q,excluded_by_two_direction_cost:true});continue;}
const edges=cache.edges[cache.keys.get(q)],w=new Uint8Array(56),counter=new Uint16Array(56*56);function rec(k,l,h){if(k<10){const [a,b]=edges[k];for(let x=0;x<=2;x++){const y=2-x;w[a]=x;w[b]=y;rec(k+1,l|(x&&a<32?1<<a:0)|(y&&b<32?1<<b:0),h|(x&&a>=32?1<<(a-32):0)|(y&&b>=32?1<<(b-32):0));}w[a]=w[b]=0;return;}footprints++;let local=2;const touched=[];for(const i of permitted){let m=1023^cache.hit(i,l,h);if(!m||!(m&(m-1)))throw Error('Unexpected earlier feasible singleton');const j=31-Math.clz32(m&-m);m&=m-1;if(m&(m-1))continue;const t=31-Math.clz32(m);for(const x of cache.edges[i][j])for(const y of cache.edges[i][t]){const z=Math.min(x,y)*56+Math.max(x,y);if(!counter[z])touched.push(z);local=Math.max(local,2+(++counter[z]));if(local>best){best=local;witness={first:q,base_deficit:[...w],extra:[G.cap[x],G.cap[y]],maximum:local};}}}for(const z of touched)counter[z]=0;maxPaths[local]=(maxPaths[local]||0)+1;}rec(0,0,0);roots.push({q,footprints,threshold_eligible_other_directions:permitted.length,maximum_capacity_by_base:maxPaths,maximum:best,witness});}return {distance:22,roots};}
const g=hillGeometry(),profile=g.classes.map(C=>({q:C[0],values:g.E.filter(r=>r!==C[0]).map(r=>[r,...[1,2].map(w=>minTwoMatchings(g.edges.get(C[0]),g.edges.get(r),w))])}));const result=double22(g,exteriorCache(g),profile);fs.writeFileSync(process.argv[2],JSON.stringify(result)+"\n");
