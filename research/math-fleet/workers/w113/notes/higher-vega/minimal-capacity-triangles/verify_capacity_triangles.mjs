import {readFileSync} from 'node:fs';
const base = new URL('../maximum-degree-policies.json', import.meta.url);
const original = JSON.parse(readFileSync(base));
const expected = JSON.parse(readFileSync(new URL('capacity-triangles.json',import.meta.url)));
const adjacency = original.adjacencyMasks;

function weightPoly(adj,mask,num=2,den=5){
  const sites=adj.map((_,i)=>i).filter(i=>mask>>i&1),n=sites.length;
  const ind=s=>sites.every(i=>!(s>>i&1)||!(adj[i]&s));
  const sets=[];for(let s=mask;s;s=(s-1)&mask)if(ind(s)&&sites.every(i=>(s>>i&1)||(s&adj[i])))sets.push(s);
  sets.sort((a,b)=>a-b);
  const rows=sites.map((_,i)=>sites.map((_,j)=>i===j?1:0)).concat(sets.map(s=>sites.map(i=>num-den*(s>>i&1))));
  const gcd=(a,b)=>b===0?Math.abs(a):gcd(b,a%b);
  const normalize=x=>{if(x.some(v=>!Number.isSafeInteger(v)))throw Error("vertex arithmetic");let g=x.reduce(gcd,0);return x.map(v=>v/g);};
  const dot=(r,x)=>r.reduce((s,b,i)=>s+b*x[i],0);
  const pop=x=>{let n=0;while(x){x&=x-1n;n++;}return n;};
  const rankCache=new Map();
  const bgcd=(a,b)=>b===0n?(a<0n?-a:a):bgcd(b,a%b);
  function rank(m){
    if(rankCache.has(m))return rankCache.get(m);
    const r=rows.filter((_,i)=>(m>>BigInt(i))&1n).map(v=>v.map(BigInt));let h=0;
    for(let j=0;j<n&&h<r.length;j++){
      let k=h;while(k<r.length&&r[k][j]===0n)k++;if(k===r.length)continue;
      [r[h],r[k]]=[r[k],r[h]];const row=r[h],c=row[j];
      for(let i=h+1;i<r.length;i++){const q=r[i][j];if(q===0n)continue;
        for(let l=j;l<n;l++)r[i][l]=c*r[i][l]-q*row[l];
        const g=r[i].reduce(bgcd,0n);if(g>1n)for(let l=j;l<n;l++)r[i][l]/=g;
      }h++;
    }
    rankCache.set(m,h);return h;
  }
  let v=sites.map((_,i)=>({x:sites.map((_,j)=>Number(i===j)),a:(1n<<BigInt(n))-1n-(1n<<BigInt(i))}));
  const rounds=[];
  for(let j=n;j<rows.length;j++){
    
    const pos=[],neg=[],out=new Map();
    for(const z of v){
      const d=dot(rows[j],z.x);if(d<0){neg.push([z,-d]);continue;}
      if(d===0)z.a|=1n<<BigInt(j);else pos.push([z,d]);
      out.set(z.x.join(','),z);
    }
    for(const [a,da] of pos)for(const [b,db] of neg){
      const common=a.a&b.a;if(pop(common)<n-2||rank(common)!==n-2)continue;
      const x=normalize(a.x.map((q,i)=>q*db+b.x[i]*da)),key=x.join(',');
      if(!out.has(key))out.set(key,{x,a:common|(1n<<BigInt(j))});
    }
    v=[...out.values()];rounds.push(v.length);
  }
  return {sites,sets,vertices:v.map(z=>z.x),rounds};
}

function rayHalves(adj,poly){
 const {sites,vertices}=poly;const n=sites.length,NB=sites.map(i=>sites.reduce((q,j,k)=>q|((adj[i]>>j&1)<<k),0));
 return vertices.map((v,ri)=>{
 const nz=v.map((x,i)=>x?i:-1).filter(i=>i>=0),m=nz.length,S=v.reduce((x,y)=>x+y,0),all=[];let min=1e20;
 for(let M=0;M<2**m;M++){let x=Array(n).fill(0),r=S;for(let j=0;j<m;j++)if(M>>j&1){x[nz[j]]=2*v[nz[j]];r-=2*v[nz[j]]}if(r<0)continue;
 const cs=r===0?[-1]:nz.filter(i=>x[i]===0&&2*v[i]>r);for(let k of cs){
 const y=x.slice();if(k!==-1)y[k]=r;const D=NB.map(N=>y.reduce((s,t,i)=>s+t*(N>>i&1),0));
 const e=y.reduce((s,t,i)=>s+t*D[i],0);if(!Number.isSafeInteger(50*e)||!Number.isSafeInteger(8*S*S)||y.some((z,i)=>z<0||z>2*v[i])||y.reduce((s,z)=>s+z,0)!==S)throw Error("physical corner arithmetic");min=Math.min(min,e);if(50*e>8*S*S)continue;
 all.push({x:y.map(t=>t/(2*S)),d:D.map(t=>t/(2*S)),val:e/(8*S*S),y});
 }}
 if(!all.length)throw Error('bad half not found '+ri);
 return {all,S,min:min/(8*S*S),nz:m};
 });}

function tripleScan(adj,poly,nsel=24,scan=true){
const cells=rayHalves(adj,poly),n=poly.sites.length,N=cells.length,S=cells.map(x=>x.S);
const options=cells.map(({all,S})=>{
 const o=all.map(z=>({v:z.y,d:poly.sites.map(i=>poly.sites.reduce((s,j,k)=>s+z.y[k]*(adj[i]>>j&1),0)),e:z.val}));
 o.sort((a,b)=>a.e-b.e);
 const taken=new Uint8Array(o.length),dist=new Float64Array(o.length);dist.fill(2);
 const h=[];for(let k=0;k<Math.min(nsel,o.length);k++){
   let j=0,best=-1e9;for(let i=0;i<o.length;i++)if(!taken[i]){const val=k===0?-o[i].e:dist[i]-2*o[i].e;if(val>best){best=val;j=i;}}
   taken[j]=1;h.push(o[j]);for(let i=0;i<o.length;i++){let u=0;for(let l=0;l<n;l++)u+=Math.abs(o[i].v[l]-o[j].v[l]);dist[i]=Math.min(dist[i],u/(2*S));}
 }return h;});
const links=Array(N*N),missP=[],bit=(x)=>31-Math.clz32(x&-x);let edges=0;
for(let i=0;i<N;i++)for(let j=i+1;j<N;j++){
 const A=options[i],B=options[j],row=new Uint32Array(A.length);let s=0;
 const bound=4*S[i]*S[j];if(!Number.isSafeInteger(25*S[i]*S[j]))throw Error("cross-product overflow");for(let l=0;l<A.length;l++){const x=A[l].v;let m=0;
   for(let k=0;k<B.length;k++){let dot=0,b=B[k].d;for(let q=0;q<n;q++)dot+=x[q]*b[q];if(25*dot<=bound){m|=1<<k;s++;}}row[l]=m;}
 edges+=s;links[i*N+j]=row;if(!s)missP.push([i,j]);
}
let inspected=0,miss=[],verified=0,hsh=0;
if(scan)for(let i=0;i<N;i++)for(let j=i+1;j<N;j++){const X=links[i*N+j];
 for(let k=j+1;k<N;k++){const Y=links[i*N+k],Z=links[j*N+k];let yes=false;
 for(let a=0;a<X.length&&!yes;a++){let c=X[a],d=Y[a];if(!d)continue;for(;c;c&=c-1){const b=bit(c);if(Z[b]&d){yes=true;hsh=(Math.imul(31,hsh)+a*1024+b*32+bit(Z[b]&d))>>>0;break;}}}
 if(!yes)miss.push([i,j,k]);else verified++;inspected++;
 }}
return {N,nsel,inspected,verified,miss,missP,edges,hsh};}

function adaptive(adj,p,root,opts={}) {
 const n=p.sites.length,sites=p.sites,weights=p.vertices.slice();
 const key=v=>v.join(','),index=new Map(weights.map((v,i)=>[key(v),i]));
 const dic=new Map(),bounds=new Map();const gcd=(a,b)=>b?gcd(b,a%b):a;
 const add=(i,j)=>{const a=weights[i],b=weights[j],A=a.reduce((s,t)=>s+t,0),B=b.reduce((s,t)=>s+t,0);
 let v=a.map((x,k)=>x*B+b[k]*A);if(v.some(x=>!Number.isSafeInteger(x)))throw Error('midpoint overflow');
 const g=v.reduce(gcd,0);v=v.map(x=>x/g);const s=key(v);if(!index.has(s)){index.set(s,weights.length);weights.push(v);}return index.get(s);};
 function cell(i){if(dic.has(i))return dic.get(i);
 const w=weights[i],c=rayHalves(adj,{sites,vertices:[w]})[0],S=c.S;
 const arr=c.all.map((o,k)=>({k,y:o.y,dy:sites.map(l=>sites.reduce((s,j,k)=>s+o.y[k]*(adj[l]>>j&1),0)),val:o.val}));
 arr.sort((a,b)=>a.val-b.val||a.k-b.k);const data={S,arr,cap:w.map(x=>x/S),min:c.min};
 dic.set(i,data);return data;}
 const good=(i,k,j,o)=>{const x=cell(i),y=cell(j),a=x.arr[k].y,b=y.arr[o].dy;
 let t=0;for(let l=0;l<n;l++)t+=a[l]*b[l];if(!Number.isSafeInteger(25*t)||!Number.isSafeInteger(4*x.S*y.S))throw Error('energy overflow');return 25*t<=4*x.S*y.S;};
 const C=new Map();function valid(i,k,j){
 let key=i+'_'+k+'_'+j;if(C.has(key))return C.get(key);const z=cell(j),a=Uint8Array.from(z.arr,(_,o)=>good(i,k,j,o));
 if(C.size<100000)C.set(key,a);return a;}
 const pref=new Map();let checks=0,steps=0;
 function solve(I,limit){
  const A=I.map(i=>({i,D:cell(i).arr.map((_,k)=>k)}));let calls=0,ans=null;
  function dfs(A,picked){if(!A.length){ans=picked;return true}if(++calls>limit)return false;
  let id=0;for(let j=1;j<A.length;j++)if(A[j].D.length<A[id].D.length)id=j;
  const {i,D}=A[id];const opts=D.slice(),pi=opts.indexOf(pref.get(i));if(pi>0)[opts[pi],opts[0]]=[opts[0],opts[pi]];
  for(const x of opts){const R=[];let fail=false;for(let j=0;j<A.length;j++)if(j!==id){
      const v=A[j],h=valid(i,x,v.i),d=v.D.filter(t=>h[t]);if(!d.length){fail=true;break}R.push({i:v.i,D:d});}
      if(!fail&&dfs(R,[...picked,[i,x]]))return true;if(calls>limit)break;}
  return false;}
  const b=dfs(A,[]);checks++;steps+=calls;if(b){for(const [i,k] of ans)pref.set(i,k);return ans;}return null;
 }
 let leaves=0,maxDepth=0,nodes=0,unresolved=0,hist={},example;
 function node(I,depth){
  nodes++;maxDepth=Math.max(maxDepth,depth);if(nodes>(opts.budget||400))return unresolved++;
  const ans=solve(I,opts.limit||200);if(ans){for(let [i,k] of ans)for(let [j,o] of ans)if(!good(i,k,j,o))throw Error('witness');leaves++;hist[depth]=(hist[depth]||0)+1;return;}
  if(depth>=(opts.depth||18)){unresolved++;if(!example)example=I;return;}
  let core=I.slice();
  for(const i of I){if(core.length<=3)break;const t=core.filter(j=>j!==i);if(!solve(t,opts.coreLimit||200))core=t;}
  let ij=null,max=-1;
  for(let a of core)for(let b of core)if(a<b){const u=cell(a),v=cell(b),d=u.cap.reduce((r,t,k)=>r+Math.abs(t-v.cap[k]),0);
    if(d>max+1e-9){max=d;ij=[a,b];}}
  const [a,b]=ij,m=add(a,b);
  node(I.map(i=>i===a?m:i),depth+1);node(I.map(i=>i===b?m:i),depth+1);
 }
 let F=0,failids=[];for(let t=0;t<root.length;t++){const u=unresolved;node(root[t],0);if(unresolved>u){F++;failids.push(t);}}return {failids,F,leaves,nodes,unresolved,maxDepth,hist,checks,steps,midpoints:weights.length-p.vertices.length,cache:C.size,example};}
const actual=[];
for(const target of expected.domains) {
  const poly=weightPoly(adjacency,target.mask,2,5);
  const initial=tripleScan(adjacency,poly,24);
  if(initial.missP.length) throw Error('segment without a physical certificate');
  const follow=adaptive(adjacency,poly,initial.miss,{budget:150000,depth:12,limit:60,coreLimit:40});
  const N=poly.vertices.length;
  const result={mask:target.mask,rays:N,segments:N*(N-1)/2,triangles:initial.inspected,
     initialTriangles:initial.verified,shortlistTriangleHash:initial.hsh,
     shortlistCompatiblePairsOfHalves:initial.edges,detailedTriangles:initial.miss.length,
     finalTriangles:initial.verified+follow.leaves,subdivisions:follow.leaves-initial.miss.length,
     maxDepth:follow.maxDepth,allCovered:follow.F===0,finalLeafDepthsAmongDetailed:follow.hist};
  if(!result.allCovered||JSON.stringify(result)!==JSON.stringify(target))throw Error(JSON.stringify(result));
  actual.push(result);
}
console.log(JSON.stringify(actual,null,2));
