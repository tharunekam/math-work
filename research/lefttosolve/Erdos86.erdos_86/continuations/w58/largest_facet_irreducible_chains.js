"use strict";
// node largest_facet_irreducible_chains.js [partition_component_entropy.json]
function iterate(records,w,lo,hi,upper,limit){function localPrimeExtensions(width,P,threshold,upper,visit,maxNodes=30000000) {
 const N=2**width,pc=x=>{let s=0;for(;x;x&=x-1)s++;return s;},low=x=>{let z=0;while(!(x&0xffffffffn)){x>>=32n;z+=32;}return z+(31-Math.clz32(Number((x&-x)&0xffffffffn)));};
 const point=Array.from({length:N},(_,i)=>1n<<BigInt(i)),all=(1n<<BigInt(N))-1n,at=Array.from({length:N},()=>[]),box=[],idx=new Map();
 for(let m=0;m<N;m++)for(let v=m;;v=(v-1)&m){const id=box.length;let q=0n,t=(N-1)^m;
  for(let k=t;;k=(k-1)&t){let x=k|v;q|=point[x];at[x].push(id);if(!k)break;}
  box.push({m,v,q,w:1<<(width-pc(m)),d:pc(m)});idx.set(m*N+v,id);if(!v)break;
 }
 const orig=P.map(([m,v])=>box[idx.get(m*N+v)]),bit=P.map((_,j)=>1n<<BigInt(j)),old=new Set(P.map(([m,v])=>idx.get(m*N+v))),owner=Array(N),base=orig.reduce((s,x)=>s+x.d*x.w,0)/2;
 for(let i=0;i<orig.length;i++)for(let x=0;x<N;x++)if((x&orig[i].m)===orig[i].v)owner[x]=i;
 for(let a of box){a.force=0n;a.block=0n;a.req=[];for(let j=0;j<P.length;j++){let b=orig[j],d=pc(a.m&b.m&(a.v^b.v));
  if(d===1){a.force|=bit[j];a.req.push(j);}else if(d===0||d===2)a.block|=bit[j];}}
 const path=[];let nodes=0,leaves=0;
 function rec(left,span,blocked,raw,rem,sw){
  let h=raw/2-(N-rem-sw);if(h+rem/2>base||width*(base+raw/2+rem/2)>2*(width+1)*base)return;
  if(++nodes>maxNodes)throw Error('node limit '+nodes);
  if(base+(raw+(width+2)*rem)/2<threshold||base+upper+N-sw<threshold)return;
  if(!left){leaves++;const tiles=P.map(([m,v],j)=>[m+((span&bit[j])?0:N),v]);for(const a of path)tiles.push([N+a.m,N+a.v]);visit(tiles,base+raw/2);return;}
  const x=low(left),j=owner[x],s=orig[j];
  if(!(blocked&bit[j])&&(left&s.q)===s.q)rec(left&~s.q,span|bit[j],blocked,raw+s.w*s.d,rem-s.w,sw+s.w);
  outer:for(const id of at[x]){if(old.has(id))continue;const a=box[id];if((left&a.q)!==a.q||(a.force&blocked)||(a.block&span))continue;
   for(const b of path)if(pc(a.m&b.m&(a.v^b.v))===2)continue outer;
   let pts=a.q,volume=0,delta=0;for(const j of a.req)if(!(span&bit[j])){const b=orig[j];if((b.q&left)!==b.q)continue outer;pts|=b.q;volume+=b.w;delta+=b.w*b.d;}
   path.push(a);rec(left&~pts,span|a.force,blocked|a.block,raw+a.w*(a.d+2)+delta,rem-a.w-volume,sw+volume);path.pop();
  }
 }
 rec(all,0n,0n,0,N,0);return {nodes,leaves};
}
function irreducible(p,n){
 const key=new Set(p.map(([m,v])=>(m<<n)|v));
 for(const [m,v]of p)for(let bits=m;bits;bits&=bits-1){let e=bits&-bits;if(key.has((m<<n)|(v^e))&&p.length>2)return false;}
 for(let i=0;i<p.length;i++)for(let j=0;j<i;j++){let [m,v]=p[i],u=p[j];m&=u[0]&~(u[1]^v);v&=m;if(!m)continue;
   let before;do{before=m;for(const[a,b]of p)if(!((b^v)&a&m)){m&=a;v&=m;if(!m)break;}}while(m&&m!==before);if(m)return false;
 }return true;}

function partitionSymmetry(seed,n){
 const N=1<<n,pc=z=>{let d=0;for(;z;z&=z-1)d++;return d;},
 deg=new Uint8Array(N),mask=new Uint16Array(N),axisCounts=Array(n).fill(0),facets=Array.from({length:n},()=>[0,0]);
 for(const[m,v]of seed){let d=pc(m),vol=1<<(n-d);for(let x=0;x<N;x++)if((x&m)===v){deg[x]=d;mask[x]=m;}
 for(let i=0;i<n;i++){if((m>>i)&1){axisCounts[i]+=vol;facets[i][(v>>i)&1]+=(d-1)*vol;}
  else{facets[i][0]+=d*vol/2;facets[i][1]+=d*vol/2;}}}
 let rootBest=null,rootList=[];
 for(let x=0;x<N;x++){
  let tags=Array.from({length:n},(_,i)=>[axisCounts[i],facets[i][(x>>i)&1],facets[i][1-((x>>i)&1)],(mask[x]>>i)&1,deg[x^(1<<i)]].join('/'));
  const key=deg[x]+'|'+tags.slice().sort().join(';');
  if(rootBest===null||key<rootBest){rootBest=key;rootList=[[x,tags]];}else if(key===rootBest)rootList.push([x,tags]);
 }
 let canonical=null, stabilizer=0;
 for(const[x,tags]of rootList){let sort=tags.slice().sort(),used=0,perm=[];
  function rec(){const j=perm.length;if(j===n){
    const to=m=>{let a=0;for(let k=0;k<n;k++)a|=((m>>perm[k])&1)<<k;return a;};
    const vals=seed.map(([m,v])=>to(m)*N+to(v^(x&m))).sort((a,b)=>a-b).join(',');
    if(canonical===null||vals<canonical){canonical=vals;stabilizer=1;}else if(vals===canonical)stabilizer++;return;}
   for(let i=0;i<n;i++)if(!(used&(1<<i))&&tags[i]===sort[j]){
    used|=1<<i;perm.push(i);rec();perm.pop();used^=1<<i;
   }
  }rec();
 }
 return {canonical,stabilizer};
}

const n=w+1,N=2**w,mask=N-1,dict=new Map();let nodes=0,raw=0,qualified=0;
for(let i=lo;i<hi;i++){let p=records[i].canon.split(",").map(Number).map(z=>[z>>w,z&mask]);let r=localPrimeExtensions(w,p,2*N-1,upper,(q,e)=>{raw++;if(q.reduce((b,a)=>b|a[0],0)!==2*N-1||!irreducible(q,n))return;qualified++;const s=partitionSymmetry(q,n);if(!dict.has(s.canonical))dict.set(s.canonical,{e,canon:s.canonical,aut:s.stabilizer});},limit);nodes+=r.nodes;}
return {lo,hi,nodes,raw,qualified,orbits:[...dict.values()]};}
function certify(n,parents,children){function partitionSymmetry(seed,n){
 const N=1<<n,pc=z=>{let d=0;for(;z;z&=z-1)d++;return d;},
 deg=new Uint8Array(N),mask=new Uint16Array(N),axisCounts=Array(n).fill(0),facets=Array.from({length:n},()=>[0,0]);
 for(const[m,v]of seed){let d=pc(m),vol=1<<(n-d);for(let x=0;x<N;x++)if((x&m)===v){deg[x]=d;mask[x]=m;}
 for(let i=0;i<n;i++){if((m>>i)&1){axisCounts[i]+=vol;facets[i][(v>>i)&1]+=(d-1)*vol;}
  else{facets[i][0]+=d*vol/2;facets[i][1]+=d*vol/2;}}}
 let rootBest=null,rootList=[];
 for(let x=0;x<N;x++){
  let tags=Array.from({length:n},(_,i)=>[axisCounts[i],facets[i][(x>>i)&1],facets[i][1-((x>>i)&1)],(mask[x]>>i)&1,deg[x^(1<<i)]].join('/'));
  const key=deg[x]+'|'+tags.slice().sort().join(';');
  if(rootBest===null||key<rootBest){rootBest=key;rootList=[[x,tags]];}else if(key===rootBest)rootList.push([x,tags]);
 }
 let canonical=null, stabilizer=0;
 for(const[x,tags]of rootList){let sort=tags.slice().sort(),used=0,perm=[];
  function rec(){const j=perm.length;if(j===n){
    const to=m=>{let a=0;for(let k=0;k<n;k++)a|=((m>>perm[k])&1)<<k;return a;};
    const vals=seed.map(([m,v])=>to(m)*N+to(v^(x&m))).sort((a,b)=>a-b).join(',');
    if(canonical===null||vals<canonical){canonical=vals;stabilizer=1;}else if(vals===canonical)stabilizer++;return;}
   for(let i=0;i<n;i++)if(!(used&(1<<i))&&tags[i]===sort[j]){
    used|=1<<i;perm.push(i);rec();perm.pop();used^=1<<i;
   }
  }rec();
 }
 return {canonical,stabilizer};
}

function geometry(p,n){const N=2**n,L=Array(N).fill(-1),h=Array(n+1).fill(0),C=Array(n).fill(0),F=Array.from({length:n},()=>[0,0]),types=[0,0,0,0,0],d=new Uint8Array(N),k=z=>z?1+k(z&(z-1)):0;for(const [j,[m,v]]of p.entries()){h[k(m)]+=1<<(n-k(m));for(let x=0;x<N;x++)if((x&m)===v){if(L[x]!==-1)throw Error("overlap");L[x]=j;d[x]=k(m)}}if(L.includes(-1))throw Error("cover");for(let x=0;x<N;x++)for(let i=0;i<n;i++)if(!(x&(1<<i))){const a=+(L[x]!==L[x^(1<<i)]);C[i]+=a;for(let j=0;j<n;j++)if(j!==i)F[j][(x>>j)&1]+=a;for(let j=i+1;j<n;j++)if(!(x&(1<<j))){let u=x^(1<<i),v=x^(1<<j),w=u^(1<<j),b=+(L[v]!==L[w]),c=+(L[x]!==L[v]),d=+(L[u]!==L[w]),z=a+b+c+d;if(z===1||z===4||z===2&&a!=b&&c!=d)throw Error("forbidden");types[z]++}}return {tileCount:p.length,degreeHistogram:h,axisEdges:C,facets:F,faceCounts:types,edges:C.reduce((s,v)=>s+v,0)}}



function irreducible(p,n){
 const key=new Set(p.map(([m,v])=>(m<<n)|v));
 for(const [m,v]of p)for(let bits=m;bits;bits&=bits-1){let e=bits&-bits;if(key.has((m<<n)|(v^e))&&p.length>2)return false;}
 for(let i=0;i<p.length;i++)for(let j=0;j<i;j++){let [m,v]=p[i],u=p[j];m&=u[0]&~(u[1]^v);v&=m;if(!m)continue;
   let before;do{before=m;for(const[a,b]of p)if(!((b^v)&a&m)){m&=a;v&=m;if(!m)break;}}while(m&&m!==before);if(m)return false;
 }return true;}

function factorPrice(p,dimension=7){
 const d=p.map(([m])=>m.toString(2).replace(/0/g,'').length),v=d.map(k=>(1<<dimension)>>k);
 const n=p.length,bits=Array.from({length:n},(_,i)=>1n<<BigInt(i)),id=new Map(bits.map((x,i)=>[x,i])),neighbors=Array(n).fill(0n),cliques=[];
 for(let i=0;i<n;i++)for(let j=0;j<i;j++){let k=p[i][0]&p[j][0]&(p[i][1]^p[j][1]);if(k&&!(k&(k-1))){neighbors[i]|=bits[j];neighbors[j]|=bits[i];}}
 function search(chosen,P,X){
  if(!P&&!X){cliques.push(chosen);return;}
  const u=P|X,pivot=id.get(u&-u);let candidates=P&~neighbors[pivot];
  while(candidates){const bit=candidates&-candidates,j=id.get(bit);candidates^=bit;
   search([...chosen,j],P&neighbors[j],X&neighbors[j]);P^=bit;X|=bit;}
 }
 search([],(1n<<BigInt(n))-1n,0n);
 const totalDegree=v.reduce((s,w,i)=>s+w*d[i],0);
 for(const exponent of [0,4]){
   const w=cliques.map(c=>1n<<BigInt(exponent*c.length)),L=w.reduce((s,x)=>s+x,0n);
   const A=p.map((_,i)=>cliques.reduce((s,c,j)=>s+(c.includes(i)?w[j]:0n),0n));
   let product=1n<<BigInt(totalDegree);for(let i=0;i<n;i++)product*=A[i]**BigInt(3*v[i]);
   const cost=L**BigInt(3*(1<<dimension));if(product>=cost){if(product!==cost && product**245n < cost**245n*(1n<<BigInt(3*totalDegree)))throw Error('strict entropy margin');return {exponent,cliques:cliques.length,equality:product===cost};}
 }throw Error('factor price fails');
}

const known=new Set(parents.map(q=>q.canon));const out=[];for(const a of children){const N=2**n,mask=N-1,p=a.canon.split(',').map(Number).map(z=>[z>>n,z&mask]),g=geometry(p,n),b=Math.max(...g.facets.flat());let how=0;
 for(let i=0;i<n;i++)for(let v=0;v<2;v++)if(g.facets[i][v]===b){const m=1<<i,omit=x=>(x&(m-1))|((x>>(i+1))<<i),q=p.filter(([f,s])=>!(f&m)||!!(s&m)===!!v).map(([f,s])=>[omit(f),omit(s)]);if(q.reduce((s,x)=>s|x[0],0)!==(1<<(n-1))-1||!irreducible(q,n-1))continue;if(known.has(partitionSymmetry(q,n-1).canonical))how++;}
 if(!how)continue;const price=factorPrice(p,n);out.push({...a,largestFacet:b,matchingFacets:how,tiles:p.length,price,shape:g.degreeHistogram,squares:g.faceCounts});}return out;}
const fs=require('node:fs'), path=require('node:path');
const fname=process.argv[2]||path.join(__dirname,'partition_component_entropy.json');
const eight=JSON.parse(fs.readFileSync(fname,'utf8')).eightIrreducibleCensus;
if(eight.tightOrbits!==12 || eight.labelled!==24514560)throw Error('incorrect eight-dimensional starting list');
let current=eight.representatives.map(t=>({canon:t.canonical,e:t.edges,aut:t.stabilizer}));
const census=[];
for(const [w,upper] of [[8,576],[9,1184]]){
 const ext=iterate(current,w,0,current.length,upper,30000000);
 const sorted=ext.orbits.sort((a,b)=>a.e-b.e||a.canon.localeCompare(b.canon));
 const next=certify(w+1,current,sorted);
 census.push({dimension:w+1,parents:current.length,nodes:ext.nodes,completions:ext.raw,
  tightIrreducibleCompletions:ext.qualified,classes:next.length,
  labelled:next.reduce((s,t)=>s+2**(w+1)*Array.from({length:w+1},(_,j)=>j+1).reduce((a,b)=>a*b,1)/t.aut,0),
  spectrum:next.map(t=>t.e),representatives:next});
 current=next;
}
console.log(JSON.stringify(census,null,2));
