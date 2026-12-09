'use strict';
function replay(){
 const out={schema:1,orbit_counts:{},covered_witnesses:0,literal_faces:0,bad_count_checks:0,local_outcomes:0,template_faces:0};
 const assert=(b,m)=>{if(!b)throw Error(m)};function parity(x){let p=0;while(x){p^=1;x&=x-1}return p}
 function geom(n){const V=1<<n,edges=[],idx=Array.from({length:n},()=>[]),even=[],odd=[];for(let x=0;x<V;x++)(parity(x)?odd:even).push(x);const ei=new Map(even.map((x,i)=>[x,i])),oi=new Map(odd.map((x,i)=>[x,i]));
 for(let i=0;i<n;i++)for(let x=0;x<V;x++)if(!(x>>i&1)){idx[i][x]=idx[i][x^1<<i]=edges.length;edges.push([x,x^1<<i,parity(x)])}
 const faces=[];const ix=(u,v)=>idx[Math.log2(u^v)][u];
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let x=0;x<V;x++)if(!(x&(1<<i|1<<j))){let a=x,b=x^1<<i,c=x^1<<j,d=x^1<<i^1<<j;let e=parity(a)?b:a,f=parity(a)?c:d,o=parity(a)?a:b,q=parity(a)?d:c;faces.push([ei.get(e),ei.get(f),oi.get(o),oi.get(q),ix(e,o),ix(f,o),ix(e,q),ix(f,q)])}
 return {V,edges,idx,even,odd,faces}}
 for(let n=2;n<=4;n++){const g=geom(n),{V,edges,idx,even,odd,faces}=g,tree=new Set();for(let x=1;x<V;x++){let y=x&(x-1);tree.add(idx[Math.log2(x^y)][y])}
 const free=edges.map((_,i)=>i).filter(i=>!tree.has(i));let count=0;
 for(let m=0;m<1<<free.length;m++){let mask=0;for(let i=0;i<free.length;i++)if(m>>i&1)mask|=1<<free[i];const ff=[];for(const [e,f,o,p,a,b,c,d] of faces){const A=mask>>>a&1,B=mask>>>b&1,C=mask>>>c&1,D=mask>>>d&1;if(!(A^B^C^D))ff.push([e,f,o,p,A^B,A^C])}
 let witness=null;for(let s=0;s<1<<(even.length-1);s++){const parent=odd.map((_,i)=>i),rel=odd.map(()=>0);function root(x){let t=0;while(parent[x]!==x){t^=rel[x];x=parent[x]}return [x,t]}let ok=true;
 for(const [e,f,o,p,q,r] of ff){if((s>>e^s>>f^q)&1)continue;const [u,x]=root(o),[v,y]=root(p),z=x^y^r^1;if(u===v){if(z){ok=false;break}}else{parent[u]=v;rel[u]=z}}
 if(ok){const lab=Array(V).fill(0);for(let i=0;i<even.length;i++)lab[even[i]]=s>>i&1;for(let i=0;i<odd.length;i++)lab[odd[i]]=root(i)[1];witness=lab;break}}
 assert(witness!==null,"orbit lacks covered representative");const bits=edges.map(([u,v],i)=>(mask>>>i&1)^witness[u]^witness[v]);for(const f of faces){const a=f.slice(4).reduce((t,e)=>t+bits[e],0);assert(a>0&&a<4,"literal covered witness");out.literal_faces++}out.covered_witnesses++;count++}
 out.orbit_counts[n]=count}
 let seed=20261209;const rnd=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed};
 for(let n=2;n<=10;n++){const {V,edges,faces}=geom(n),present=edges.map(e=>e[2]),missing=Array.from({length:V},()=>[]);for(let k=0;k<edges.length;k++)if(!present[k]){const [u,v]=edges[k];missing[u].push(v);missing[v].push(u)}
 assert(present.reduce((a,b)=>a+b,0)*2===edges.length,"template half");
 for(const f of faces){const ids=f.slice(4),a=ids.filter(i=>present[i]),b=ids.filter(i=>!present[i]);assert(a.length===2&&b.length===2,"template square");assert(edges[b[0]].slice(0,2).some(x=>edges[b[1]].slice(0,2).includes(x)),"adjacent missing");out.template_faces++}
 const trials=n<=4?1<<(V-1):64;
 for(let s=0;s<trials;s++){const lab=Array.from({length:V},(_,x)=>n<=4?(x===0?0:s>>>(x-1)&1):rnd()>>>31);let B=0,M=0;
 const cut=edges.map(([u,v])=>lab[u]^lab[v]);for(const f of faces){const a=f.slice(4).filter(i=>present[i]),b=f.slice(4).filter(i=>!present[i]);if(cut[b[0]]===cut[b[1]])B++;
 if(n<=5){let successes=0;for(let j=0;j<4;j++){const x=[cut[a[0]]^(j&1),cut[a[1]]^(j>>1),cut[b[0]],cut[b[1]]];if(x.every(y=>y===x[0]))successes++;out.local_outcomes++}assert(successes===Number(cut[b[0]]===cut[b[1]]),"one monochrom assignment")}}
 for(const ns of missing){let k=ns.length,z=ns.reduce((a,x)=>a+lab[x],0);M+=z*(z-1)/2+(k-z)*(k-z-1)/2}
 assert(B===M,"missing wedge count");assert(16*B>=V*n*(n-4),"universal bad square bound");out.bad_count_checks++}
 }
 return out;
}
console.log(JSON.stringify(replay(),null,2));
