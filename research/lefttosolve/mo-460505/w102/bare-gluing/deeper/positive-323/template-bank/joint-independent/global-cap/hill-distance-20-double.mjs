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
function doubleExteriorTwenty(G,cache){
 const rec=[],solutions=[],members=[];for(const cl of G.classes){const q=cl[0],mat=cache.edges[cache.keys.get(q)],histo={},local=[];
  function dfs(j,lo,hi,lo2,hi2){if(j<mat.length){
   const [a,b]=mat[j];function add(x,l,h){return x<32?[l|(1<<x),h]:[l,h|(1<<(x-32))];}
   const [la,ha]=add(a,lo,hi),[lb,hb]=add(b,lo,hi),[lx,hx]=add(b,la,ha),[l2a,h2a]=add(a,lo2,hi2),[l2b,h2b]=add(b,lo2,hi2);
   dfs(j+1,la,ha,l2a,h2a);dfs(j+1,lx,hx,lo2,hi2);dfs(j+1,lb,hb,l2b,h2b);return;}
   const cap=[];let total=0;for(let v=0;v<G.E.length;v++)if(cache.hit(v,lo,hi)===1023){
    let both=true,free=cache.hit(v,lo2,hi2);for(let r=(~free)&1023;r;r&=r-1){const e=cache.edges[v][31-Math.clz32(r&-r)];if(e.some(x=>x<32?!(lo&(1<<x)):!(hi&(1<<(x-32))))){both=false;break;}}
    const n=both?2:1;total+=n;cap.push([G.E[v],n]);
   }
   histo[total]=(histo[total]||0)+1;if(total>=20){const H=G.cap.flatMap((z,i)=>{const one=i<32?lo&(1<<i):hi&(1<<(i-32)),two=i<32?lo2&(1<<i):hi2&(1<<(i-32));return one?[[z,two?2:1]]:[];});local.push({q,deficits:H,available:cap,total});}
  }dfs(0,0,0,0,0);solutions.push(...local);rec.push({first_doubled_exterior:q,orbit_size:cl.length,trials:59049,number_reaching_twenty:local.length,capacity_histogram:histo});
 }
 return {weighted_deficit:20,all_doubled_exterior_root_orbits:rec,solutions};
}
const G=hillGeometry(),r=doubleExteriorTwenty(G,exteriorCache(G));fs.writeFileSync(process.argv[2],JSON.stringify(r)+"\n");console.log(JSON.stringify(r.all_doubled_exterior_root_orbits.map(x=>x.capacity_histogram)));