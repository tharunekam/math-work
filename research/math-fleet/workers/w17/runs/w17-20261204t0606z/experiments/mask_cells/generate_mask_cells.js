#!/usr/bin/env node
"use strict";
// Deterministic bounded certificate search. Run with Node.js; no dependencies.
// Floating-point discovery is never accepted as a proof; use the independent
// BigInt checker on the emitted rational certificate file.
function literalAdj(i,j) {
 if(i<8&&j<8){const d=(j+8-i)%8;return 3<=d&&d<=5;}
 if(j<8)return literalAdj(j,i);
 if(i<8){const q=j-8;return([0,3].includes(q)&&i<3)||([1,4].includes(q)&&3<=i&&i<6)||([2,5].includes(q)&&6<=i);}
 const a=i-8,b=j-8;return(a<6&&b<6&&((a+1)%6===b||(b+1)%6===a))||(a===6&&[0,2,4,7].includes(b))||(b===6&&[0,2,4,7].includes(a))||(a===7&&[1,3,5,6].includes(b))||(b===7&&[1,3,5,6].includes(a));
}
function exactCellRows(mask,j,caps,oriented,D=10000) {
 const im=Array.from({length:16},(_,i)=>(mask>>i)&1),zero=()=>Array(16).fill(0);
 const rows=[{tag:'mask_mass',a:im.map(x=>2*x),b:1},{tag:'pivot_capacity',a:im.map((x,i)=>-2*x-(i===j?2:0)),b:-1}];
 const map=new Map(caps);
 for(const[k,u]of caps){const a=zero();if(k===j){for(let i=0;i<16;i++)a[i]=-2*D*im[i];rows.push({tag:'pivot_upper',a,b:2*u-D});}else{a[k]=D;rows.push({tag:'weight_upper',a,b:u});}}
 const a=zero();let con=0;
 for(const[s,t]of oriented){const v=25*map.get(s);if(t===j){con+=v;for(let i=0;i<16;i++)a[i]-=2*v*im[i];}else a[t]+=2*v;}
 rows.push({tag:'energy_upper',a,b:D-con});return rows;
}



function solveLP(A,b,c) {
 const m=b.length,n=c.length,eps=1e-9;
 const D=Array.from({length:m+2},()=>Array(n+2).fill(0));
 const B=Array(m),N=Array(n+1);
 for(let i=0;i<m;i++){for(let j=0;j<n;j++)D[i][j]=A[i][j];B[i]=n+i;D[i][n]=-1;D[i][n+1]=b[i];}
 for(let j=0;j<n;j++){N[j]=j;D[m][j]=-c[j];}N[n]=-1;D[m+1][n]=1;
 function pivot(r,s){
  const q=1/D[r][s];
  for(let i=0;i<m+2;i++)if(i!==r)for(let j=0;j<n+2;j++)if(j!==s)D[i][j]-=D[r][j]*D[i][s]*q;
  for(let j=0;j<n+2;j++)if(j!==s)D[r][j]*=q;
  for(let i=0;i<m+2;i++)if(i!==r)D[i][s]*=-q;
  D[r][s]=q;[B[r],N[s]]=[N[s],B[r]];
 }
 function run(phase){
  const row=phase===1?m+1:m;
  for(let count=0;count<200000;count++){
   let s=-1;
   for(let j=0;j<=n;j++)if(!(phase===2&&N[j]===-1)){
    if(s===-1||D[row][j]<D[row][s]-eps||(Math.abs(D[row][j]-D[row][s])<=eps&&N[j]<N[s]))s=j;
   }
   if(s===-1||D[row][s]>=-eps)return true;
   let r=-1;
   for(let i=0;i<m;i++)if(D[i][s]>eps){
    if(r===-1||D[i][n+1]/D[i][s]<D[r][n+1]/D[r][s]-eps||
      (Math.abs(D[i][n+1]/D[i][s]-D[r][n+1]/D[r][s])<=eps&&B[i]<B[r]))r=i;
   }
   if(r===-1)return false;
   pivot(r,s);
  }
  throw Error("LP pivot limit");
 }
 let r=0;for(let i=1;i<m;i++)if(D[i][n+1]<D[r][n+1])r=i;
 if(D[r][n+1]<-eps){
  pivot(r,n);if(!run(1)||D[m+1][n+1]<-eps||Math.abs(D[m+1][n+1])>eps)return {status:"infeasible"};
  for(let i=0;i<m;i++)if(B[i]===-1){
   let s=-1;for(let j=0;j<=n;j++)if(Math.abs(D[i][j])>eps&&(s===-1||N[j]<N[s]))s=j;
   if(s>=0)pivot(i,s);
  }
 }
 if(!run(2))return {status:"unbounded"};
 const x=Array(n).fill(0),dual=Array(m).fill(0);
 for(let i=0;i<m;i++)if(B[i]>=0&&B[i]<n)x[B[i]]=D[i][n+1];
 for(let j=0;j<=n;j++)if(N[j]>=n)dual[N[j]-n]=D[m][j];
 return {status:"optimal",value:D[m][n+1],x,dual};
}


function makePairEnumerator(edges) {
 const N=65536,full=N-1,nb=Array(16).fill(0);
 for(const [i,j] of edges){nb[i]|=1<<j;nb[j]|=1<<i;}
 const low=new Int8Array(N),rest=new Int32Array(N);for(let m=1;m<N;m++){const b=m&-m;low[m]=31-Math.clz32(b);rest[m]=m^b;}
 const mass=new Float64Array(N),energy=new Float64Array(N);
 return function(w,paired=true){
  for(let m=1;m<N;m++){const j=low[m],r=rest[m];mass[m]=mass[r]+w[j];energy[m]=energy[r]+w[j]*mass[r&nb[j]];}
  let best=Infinity,bmask=-1,bj=-1,br=0,first=0,second=0;
  for(let m=0;m<N;m++){
   const r=.5-mass[m];if(r< -1e-12)continue;
   let avail=full^m;
   while(avail){const b=avail&-avail,j=31-Math.clz32(b);avail^=b;if(r>w[j]+1e-12)continue;
    const cm=full^m^b, e1=2*(energy[m]+r*mass[m&nb[j]]), e2=2*(energy[cm]+(w[j]-r)*mass[cm&nb[j]]);
    const value=paired?e1+e2:e1;
    if(value<best){best=value;bmask=m;bj=j;br=r;first=e1;second=e2;}
   }
  }
  return {value:best,mask:bmask,pivot:bj,residual:br,first,second};
 };
}

function makeMaskTemplate(w,mask,pivot,edges,step=10000) {
 const n=16,m=mask,j=pivot,full=m|(1<<j),zero=()=>Array(n).fill(0),mass=w.reduce((s,x,i)=>s+((m>>i)&1)*x,0),r=.5-mass;
 if(r < -1e-8||r>w[j]+1e-8)return null;
 const f=w.map((x,i)=>m>>i&1?x:i===j?r:0),E=edges.filter(([u,v])=>(full>>u&1)&&(full>>v&1));
 const exactQ=2*E.reduce((s,[u,v])=>s+f[u]*f[v],0);
 if(exactQ>=.04-1e-9)return null;
 const ids=[...new Set(E.flat())],chosen=[];
 // Enumerate minimal endpoint covers; lower-cardinality covers need fewer branches.
 let best=null;
 for(let sub=0;sub<2**ids.length;sub++){
  const chosen=ids.filter((_,i)=>sub>>i&1);
  if(best&&chosen.length>best.cnt)continue;
  const S=new Set(chosen);if(!E.every(([u,v])=>S.has(u)||S.has(v)))continue;
  const oriented=E.map(([u,v])=>{
    if(S.has(u)&&S.has(v))return f[u]>=f[v]?[u,v]:[v,u];
    return S.has(u)?[u,v]:[v,u];
  });
  const slope=2*oriented.reduce((s,[a,b])=>s+f[b],0);
  const delta=slope>0?(.04-exactQ)*.55/slope:.15;
  const cap=new Map(chosen.map(i=>[i,Math.ceil((Math.max(f[i],0)+delta)*step)/step]));
  const ub=2*oriented.reduce((s,[a,b])=>s+cap.get(a)*f[b],0);
  if(ub>=.04-1e-10)continue;
  const cnt=chosen.length,score=delta+(.04-ub);
  if(!best||cnt<best.cnt||cnt===best.cnt&&score>best.score)best={cnt,score,cap,oriented};
 }
 if(!best)return null;
 const rows=[];
 const im=Array.from({length:n},(_,i)=>(m>>i)&1);
 rows.push({a:im,b:.5,tag:"mask_mass"});
 rows.push({a:im.map((x,i)=>-x-(i===j?1:0)),b:-.5,tag:"pivot_capacity"});
 for(const [k,U]of best.cap){if(k===j){rows.push({a:im.map(x=>-x),b:U-.5,tag:"pivot_upper"});}
 else{const a=zero();a[k]=1;rows.push({a,b:U,tag:"weight_upper"});}}
 const a=zero();let c=0;
 for(const[u,v]of best.oriented){const coef=2*best.cap.get(u);if(v===j){c+=coef*.5;for(let i=0;i<n;i++)a[i]-=coef*im[i];}else a[v]+=coef;}
 rows.push({a,b:.04-c,tag:"energy_upper"});
 return {mask:m,pivot:j,edges:E,oriented:best.oriented,caps:[...best.cap],rows,centerEnergy:exactQ};
}

function carveTemplates(cfg,solveLP,templates,initialCells=[[]],limit=20000,timeout=20000) {
 const n=16,ones=Array(n).fill(1),zero=Array(n).fill(0),A=[],b=[];
 for(const m of cfg.maxInd){A.push(Array.from({length:n},(_,i)=>(m>>i)&1));b.push(.4);}
 A.push(ones,ones.map(x=>-x),Array.from({length:n},(_,i)=>i<8?1:0),Array.from({length:n},(_,i)=>((38144>>i)&1)-((27136>>i)&1)));b.push(1,-1,.5,0);
 for(let j=0;j<n;j++){A.push(Array.from({length:n},(_,i)=>i===j?1:0));b.push(17/80);}
 for(const C of cfg.cycles){A.push(Array.from({length:n},(_,i)=>-3*((C.bad>>i)&1)-2*((C.twin>>i)&1)));b.push(-.08);}
 let cells=initialCells,certified=0,lps=0;const t0=Date.now(),byTemplate=[];
 for(let tid=0;tid<templates.length;tid++){
 const T=templates[tid],next=[],t1=Date.now();let cut=0,nocut=0,stats={};
 for(let k=0;k<cells.length;k++){if(lps>limit||Date.now()-t0>timeout){return{completed:false,tid,processed:k,pending:cells.length-k,certified,lps,remaining:cells.length,byTemplate,ms:Date.now()-t0};}
   const rows=cells[k],ra=[...A,...rows.map(o=>o.a)],rb=[...b,...rows.map(o=>o.b)];
   lps++;const hit=solveLP([...ra,...T.rows.map(o=>o.a)],[...rb,...T.rows.map(o=>o.b)],zero);
   if(hit.status==="infeasible"){next.push(rows);nocut++;continue;}
   if(hit.status!=="optimal")throw Error("LP status "+hit.status);
   cut++;const prefix=[...rows];
   for(const line of T.rows){lps++;const upper=solveLP(ra,rb,line.a);if(upper.status!=="optimal")throw Error("prefix infeasible");
     if(upper.value>line.b+1e-8){next.push([...prefix,{a:line.a.map(x=>-x),b:-line.b,tag:"not_"+line.tag}]);}
     prefix.push(line);ra.push(line.a);rb.push(line.b);
   }
   certified++;
 }
 byTemplate.push({tid,input:cells.length,intersected:cut,disjoint:nocut,unresolved:next.length,ms:Date.now()-t1});
 cells=next;
 }
 return{completed:true,certified,lps,remaining:cells.length,byTemplate,ms:Date.now()-t0,cells};
}


function generate() {
 const ix=Array.from({length:16},(_,i)=>i),edges=[];
 for(let i=0;i<16;i++)for(let j=i+1;j<16;j++)if(literalAdj(i,j))edges.push([i,j]);
 const nb=ix.map(i=>ix.reduce((m,j)=>m+(literalAdj(i,j)?1<<j:0),0));
 const ind=new Set();for(let m=0;m<65536;m++)if(edges.every(([i,j])=>(m&((1<<i)|(1<<j)))!==((1<<i)|(1<<j))))ind.add(m);
 const maxInd=[...ind].filter(m=>ix.every(i=>(m>>i&1)||!ind.has(m|(1<<i))));
 const cycles=[];for(let m=0;m<65536;m++){const ids=ix.filter(i=>m>>i&1);if(ids.length!==5||!ids.every(i=>ids.filter(j=>literalAdj(i,j)).length===2))continue;let good=0;for(const i of ix)if(ids.filter(j=>literalAdj(i,j)).length===2)good|=1<<i;cycles.push({C:m,bad:65535^good,twin:good^m});}
 const reg=[1,3,3,3,3,1,3,3,7,7,6,7,7,6,1,1].map(x=>x/62);
 const mass=(a,m)=>a.reduce((s,v,i)=>s+((m>>i)&1)*v,0),dot=(a,b)=>a.reduce((s,v,i)=>s+v*b[i],0);
 const A=[],b=[];for(const m of maxInd){A.push(ix.map(i=>(m>>i)&1));b.push(.4);}
 A.push(ix.map(i=>1),ix.map(i=>-1),ix.map(i=>i<8?1:0),ix.map(i=>[8,10,12,15].includes(i)?1:[9,11,13,14].includes(i)?-1:0));b.push(1,-1,.5,0);
 for(let j=0;j<16;j++){A.push(ix.map(i=>i===j?1:0));b.push(17/80);}
 let seed=112119;const rand=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed+.5)/4294967296;};
 const extremes=[];for(let i=0;i<400;i++){const q=solveLP(A,b,ix.map(()=>rand()-.5));if(q.status!=="optimal")throw Error(q.status);extremes.push(q.x.map((x,i)=>.99*x+.01*reg[i]));}
 seed=8381;const samples=[];for(let k=0;k<1600;k++){const a=extremes[Math.floor(rand()*extremes.length)],b=rand()<.3?reg:extremes[Math.floor(rand()*extremes.length)],t=rand(),w=a.map((x,i)=>t*x+(1-t)*b[i]);if(Math.max(...nb.map(m=>mass(w,m)))<=13601/40000+1e-10)continue;if(cycles.some(C=>3*mass(w,C.bad)+2*mass(w,C.twin)<=.08+1e-10))continue;samples.push(w);}
 const solveMask=makePairEnumerator(edges),templates=[];
 for(let k=0;k<100;k++){const w=samples[Math.floor(rand()*samples.length)],q=solveMask(w,false),T=makeMaskTemplate(w,q.mask,q.pivot,edges);if(T&&!templates.some(t=>t.mask===T.mask&&t.pivot===T.pivot&&JSON.stringify(t.caps)===JSON.stringify(T.caps)))templates.push(T);}
 const seen=new Set(),greedy=[];for(let k=0;k<Math.min(15,templates.length);k++){let best=null,num=0;for(const q of templates){if(greedy.includes(q))continue;const hits=samples.map((w,i)=>!seen.has(i)&&q.rows.every(r=>dot(r.a,w)<=r.b+1e-10)?i:-1).filter(i=>i>=0);if(hits.length>num){num=hits.length;best={q,hits};}}if(!best)break;greedy.push(best.q);for(const i of best.hits)seen.add(i);}
 function rational(w){const d=1000000000,a=w.map(x=>Math.floor(x*d));const mx=a.indexOf(Math.max(...a));a[mx]+=d-a.reduce((s,x)=>s+x,0);const g=mass(a,38144)-mass(a,27136);if(g>0){const aa=[8,10,12,15].sort((i,j)=>a[j]-a[i])[0],bb=[9,11,13,14].sort((i,j)=>a[j]-a[i])[0],r=Math.ceil(g/2);a[aa]-=r;a[bb]+=r;}return{denominator:d,numerators:a};}
 const wr=samples.map(rational);
 const cells=templates.map((t,id)=>{const caps=t.caps.map(([i,v])=>[i,Math.round(10000*v)]),rows=exactCellRows(t.mask,t.pivot,caps,t.oriented);const witness=wr.find(w=>rows.every(r=>r.a.reduce((s,x,i)=>s+x*w.numerators[i],0)<=r.b*w.denominator));return{id,mask:t.mask,pivot:t.pivot,caps,oriented:t.oriented,rows,witness:witness??null};});
 const cert={format:"vega-mask-polyhedral-certificates-v1",cap_denominator:10000,scope:"Each cell is an implication from its rational rows, w>=0, to an exact feasible mask of single ordered energy <=1/25. Coverage of the union over the whole H1 domain is NOT claimed.",cells};
 const proportions=[1,4,8,15,templates.length].map(k=>{const chosen=k===templates.length?templates:greedy.slice(0,k);return{templates:k,covered:samples.filter(w=>chosen.some(t=>t.rows.every(r=>dot(r.a,w)<=r.b+1e-10))).length,benchmark_size:samples.length};});
 const carving=carveTemplates({edges,maxInd,nb,cycles},solveLP,greedy.slice(0,4),[[]],30000,600000);
 const carving_report={completed:carving.completed,certified_pieces:carving.certified,LPs:carving.lps,remaining_polyhedra:carving.remaining,by_template:carving.byTemplate.map(({ms,...q})=>q)};
 return{certificate:cert,report:{graph_edges:edges.length,maximal_independent:maxInd.length,induced_C5:cycles.length,LP_points:400,benchmark_size:samples.length,generated_templates:templates.length,greedy_order:greedy.map(t=>templates.indexOf(t)),benchmark_proportions:proportions,exploratory_carving:carving_report,scope:"LP and coverage diagnostics use floating point and are not a global proof. Run the independent BigInt verifier on certificate JSON."}};
}
const fs = require("node:fs");
const output = process.argv[2] || "mask_cells.json";
const q = generate();
fs.writeFileSync(output, JSON.stringify(q.certificate) + "\n");
process.stdout.write(JSON.stringify(q.report, null, 2) + "\n");
