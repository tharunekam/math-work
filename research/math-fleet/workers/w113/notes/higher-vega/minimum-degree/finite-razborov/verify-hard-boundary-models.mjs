import { readFileSync } from 'node:fs';
import { execFileSync } from 'node:child_process';
import { fileURLToPath, pathToFileURL } from 'node:url';
const read=name=>JSON.parse(readFileSync(new URL(name,import.meta.url),'utf8'));
function det(rows){let a=rows.map(r=>r.map(BigInt)),n=a.length,sg=1n,den=1n;for(let i=0;i<n-1;i++){let p=i;while(p<n&&!a[p][i])p++;if(p===n)return 0n;if(p!==i){[a[i],a[p]]=[a[p],a[i]];sg=-sg}let d=a[i][i];for(let j=i+1;j<n;j++)for(let k=i+1;k<n;k++)a[j][k]=(a[j][k]*d-a[j][i]*a[i][k])/den;den=d}return sg*a[n-1][n-1]}
function characterize(sites,w,edges){
 const n=w.length,K=w.reduce((a,b)=>a+b,0),cap=w.map(x=>2*x),mask=w.map(()=>0);for(const[i,j]of edges){mask[i]|=1<<j;mask[j]|=1<<i;}
 const W=Array(1<<n).fill(0),Q=Array(1<<n).fill(0),sum=x=>x.reduce((a,b)=>a+b,0);
 for(let m=1;m<1<<n;m++){const b=m&-m,j=31-Math.clz32(b),u=m-b;W[m]=W[u]+w[j];Q[m]=Q[u]+w[j]*W[u&mask[j]];}
 let best=Infinity,count=0;const all=new Set(),opt=new Map();
 for(let m=0;m<1<<n;m++)for(let p=0;p<n;p++)if(!(m>>p&1)){
   const a=K-2*W[m];if(a<0||a>cap[p])continue;count++;
   const id=a===0||a===cap[p]?(m|(a===0?0:1<<p))+'/.':m+'/'+p+'/'+a;
   all.add(id);const z=4*Q[m]+2*a*W[m&mask[p]];if(z<best){best=z;opt.clear();}
   if(z===best)opt.set(id,cap.map((v,j)=>m>>j&1?v:j===p?a:0));}
 const pts=[...opt.values()],faces=new Map();
 for(let b=1;b<1<<pts.length;b++){const P=pts.filter((_,i)=>b>>i&1),fix=cap.map((v,j)=>P.every(y=>y[j]===0)?0:P.every(y=>y[j]===v)?v:null),free=cap.flatMap((_,i)=>fix[i]===null?[i]:[]);
 if(free.some(i=>free.some(j=>mask[i]>>j&1)))continue;const slope=free.map(i=>sum(fix.map((v,j)=>v!==null&&(mask[i]>>j&1)?v:0)));
 if(!slope.every(z=>z===slope[0]))continue;const vertices=pts.flatMap((y,i)=>fix.every((z,j)=>z===null||z===y[j])?[i]:[]);
 faces.set(fix.join('/'),{free:free.map(i=>sites[i]),vertices,dimension:Math.max(0,free.length-1)});}
 const F=[...faces.values()],maximal=F.filter(f=>!F.some(t=>t.vertices.length>f.vertices.length&&f.vertices.every(i=>t.vertices.includes(i))));
 const comps=[];for(let i=0;i<pts.length;i++){if(comps.some(c=>c.includes(i)))continue;let c=[i];for(let j=0;j<c.length;j++)for(let t of maximal)if(t.vertices.includes(c[j]))for(let v of t.vertices)if(!c.includes(v))c.push(v);comps.push(c);}
 return{feasible_pivots:count,distinct_vertices:all.size,energy:[best,4*K*K],minimizing_vertices:pts,maximal_faces:maximal,components:comps};
}
function verify(graph,packet,soft){
 const H=[417,834,676,360,720],sum=a=>a.reduce((x,y)=>x+y,0),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),gcd=(a,b)=>b?gcd(b,a%b):a,check=(p,s)=>{if(!p)throw Error(s);};
 const L=Array.from({length:2048},(_,i)=>i).filter(m=>graph.edges.every(([i,j])=>!(m>>i&1&&m>>j&1))),reflect=m=>sum(Array.from({length:11},(_,i)=>((m>>i)&1)*(1<<(i===10?10:(i<5?0:5)+(7-i%5)%5))));
 let out=[];
 for(const [k,c]of packet.cases.entries()){
 const D=c.directions,T=D.map(i=>H[i]),U=k===0?[19,56]:[20,59],r=soft.trianglefree_neighbor_degree_certificates[k];
 check(eq(r.directions,D)&&eq(r.upper,U),'original weak-witness source');
 for(const [i,q] of r.leaf_caps.entries())if(q[0]*U[1]===q[1]*U[0])check(r.losses_on_direction_types[i].every(([s,h])=>s>0),'every equality witness hard');
 let roots=[],leaves=0;
 function visit(t,ex,yes,path){
   if('i'in t){const {i,a}=t;check(Number.isInteger(i)&&i>=0&&i<T.length&&L.includes(a)&&!(T[i]&a)&&!ex[i].includes(a)&&!yes.some(([u,v])=>i===u&&a===v),'actual edge branch');visit(t.no,ex.map((z,j)=>j===i?[...z,a]:z),yes,path+'0');visit(t.yes,ex,[...yes,[i,a]],path+'1');return;}
   leaves++;const A=m=>{const b=T.map((s,i)=>!(m&s)&&!ex[i].includes(m));return graph.R.map((_,i)=>2*(m>>i&1)).concat(b.map(z=>2*+z),yes.map(([u,a])=>+(b[u]||!(m&a))))};
   const v=t.dual;check(v.length===11+D.length+yes.length&&v.every(z=>Number.isSafeInteger(z)&&z>=0)&&sum(v)>0,'integer dual');
   const score=m=>sum(A(m).map((x,i)=>x*v[i])),M=Math.max(...L.map(score)),N=2*sum(v);
   check(M*t.cap[1]===N*t.cap[0]&&M*U[1]<=N*U[0],'hard leaf bound');
   if(M*U[1]!==N*U[0]){check(t.supply===undefined,'strictly lower leaf');return;}
   const sites=L.filter(m=>score(m)===M),n=sites.length;
   check(v.every(z=>z>0)&&eq(sites,t.supply.map(z=>z[0]))&&n===v.length,'all positive equality constraints and support');
   const w=t.supply.map(z=>z[1]),K=sum(w),d=U[0],B=v.map((_,i)=>sites.map(m=>A(m)[i])),determinant=Number(det(B));
   check(K===U[1]&&w.every(z=>Number.isInteger(z)&&z>0)&&w.reduce(gcd)===1&&determinant!==0&&B.every(r=>sum(r.map((z,i)=>z*w[i]))===2*d),'unique positive primitive supply');
   const cap=sites.map(m=>sum(w.map((x,j)=>m&sites[j]?0:x))),large=w.flatMap((_,i)=>cap[i]>d?[i]:[]);
   check(cap.every(x=>x>=d)&&large.length===2&&!(sites[large[0]]&sites[large[1]]),'only one unsaturated pair');
   const f=sites.findIndex((m,i)=>cap[i]===d&&large.every(j=>!(m&sites[j])));check(f>=0,'forced common neighbor');
   const E=(i,j)=>!(sites[i]&sites[j])&&!(large.includes(i)&&large.includes(j)),edges=[];
   for(let i=0;i<n;i++){check(sum(w.map((z,j)=>E(i,j)?z:0))===d,'physical degrees');check(graph.R.every((r,j)=>((sites[i]>>j)&1)===+E(i,sites.indexOf(r))),'original mark binding');
    for(let j=0;j<i;j++)if(E(i,j)){check(sites.every((_,k)=>!E(i,k)||!E(j,k)),'triangle');edges.push([j,i]);}}
   const half=characterize(sites,w,edges),m=k===0?2:4;
   check(half.components.length===2&&half.components.every(C=>C.length===m)&&half.maximal_faces.every(f=>f.dimension===1&&f.vertices.length===2)&&half.minimizing_vertices.every((_,i)=>half.maximal_faces.filter(f=>f.vertices.includes(i)).length===(k===0?1:2)),'two segments or two four-cycles');
   roots.push({path,determinant,ex,yes,sites,weights:w,degree:d,total:K,forced:sites[f],removed_pair:large.map(i=>sites[i]),edge_pairs:edges.map(([i,j])=>[sites[i],sites[j]]),half});
 }
 visit(c.tree,T.map(()=>[]),[],'');check(roots.length===2,'number of equality branches');
 const [a,b]=roots;check(a.sites.every((m,i)=>b.weights[b.sites.indexOf(reflect(m))]===a.weights[i]),'reflection of weights');
 const key=([i,j])=>[i,j].sort((a,b)=>a-b).join(','),set=new Set(b.edge_pairs.map(key));check(a.edge_pairs.length===b.edge_pairs.length&&a.edge_pairs.every(([i,j])=>set.has(key([reflect(i),reflect(j)]))),'reflection of physical graph');
 out.push({directions:D,hard_leaves:leaves,equality_branches:roots.map(t=>({path:t.path,determinant:t.determinant,excluded:t.ex,positive:t.yes})),model:roots.find(z=>z.sites.includes(532))});
 }
 return{schema:packet.schema,models:out};
}
export {det, characterize};
if(process.argv[1] && pathToFileURL(process.argv[1]).href===import.meta.url){
  const original=read('./verified-jin.json');
  const soft=JSON.parse(execFileSync(process.execPath,[fileURLToPath(new URL('./verify-neighbor-branches.mjs',import.meta.url))],{encoding:'utf8'}));
  console.log(JSON.stringify(verify(original.data??original,read('./hard-boundary-trees.json'),soft),null,2));
}
