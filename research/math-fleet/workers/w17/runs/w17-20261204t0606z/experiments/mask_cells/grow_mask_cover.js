#!/usr/bin/env node
"use strict";
// Bounded separation-and-certification: no infeasibility result is used as a proof.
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
function verifyCellFile(obj) {
 const assert=(ok,msg)=>{if(!ok)throw Error(msg);};
 assert(obj.format==="vega-mask-polyhedral-certificates-v1","unrecognized format");
 const D=BigInt(obj.cap_denominator);assert(D===10000n,"cap fixed denominator mismatch");
 const ix=Array.from({length:16},(_,i)=>i),edges=[];
 for(const i of ix){assert(!literalAdj(i,i),"loop");for(const j of ix)assert(literalAdj(i,j)===literalAdj(j,i),"asymmetry");for(let j=i+1;j<16;j++)if(literalAdj(i,j))edges.push([i,j]);}
 assert(edges.length===41,"wrong edge count");
 const independent=[];for(let m=0;m<65536;m++)if(edges.every(([i,j])=>(m&((1<<i)|(1<<j)))!==((1<<i)|(1<<j))))independent.push(m);
 const neighbor=ix.map(i=>ix.reduce((s,j)=>s+(literalAdj(i,j)?1<<j:0),0));
 const C=[];for(let m=0;m<65536;m++){const id=ix.filter(i=>m>>i&1);if(id.length!==5||!id.every(i=>id.filter(j=>literalAdj(i,j)).length===2))continue;let good=0;for(const i of ix)if(id.filter(j=>literalAdj(i,j)).length===2)good|=1<<i;C.push({bad:65535^good,twin:good^m});}
 assert(C.length===158,"wrong C5 count");
 const zero=()=>Array(17).fill(0n),zeroPoly=()=>Array(17*17).fill(0n);
 const addProd=(poly,a,b,coef)=>{for(let i=0;i<17;i++)for(let j=0;j<17;j++)poly[Math.min(i,j)*17+Math.max(i,j)]+=coef*a[i]*b[j];};
 const one=zero();one[0]=1n;
 let withWitness=0;const ids=new Set();
 for(const cell of obj.cells){
  assert(!ids.has(cell.id),"duplicate ID");ids.add(cell.id);
  const m=cell.mask,j=cell.pivot,cap=new Map(cell.caps.map(([i,n])=>[i,BigInt(n)]));
  assert(Number.isInteger(m)&&m>=0&&m<65536&&Number.isInteger(j)&&j>=0&&j<16&&!(m>>j&1),"mask/pivot");
  const supp=m|(1<<j),selected=edges.filter(([a,b])=>(supp>>a&1)&&(supp>>b&1));
  const key=(a,b)=>Math.min(a,b)+":"+Math.max(a,b);
  assert(cap.size===cell.caps.length&&cell.caps.every(([k,u])=>ix.includes(k)&&((supp>>k)&1)&&Number.isSafeInteger(u)&&u>=0),"caps");
  const oriented=new Set();for(const [u,v] of cell.oriented){assert(cap.has(u)&&u!==v&&literalAdj(u,v)&&(supp>>u&1)&&(supp>>v&1),"oriented edge hypothesis");const h=key(u,v);assert(!oriented.has(h),"duplicate edge");oriented.add(h);}
  assert(oriented.size===selected.length&&selected.every(([a,b])=>oriented.has(key(a,b))),"induced edges must each occur once");
  // F_k represents 2 times the actual filled amount as an affine polynomial
  // in 1,w_0,...,w_15. Every coefficient calculation below is exact BigInt.
  const F=ix.map(k=>{const u=zero();if(m>>k&1)u[k+1]=2n;else if(k===j){u[0]=1n;for(const i of ix)if(m>>i&1)u[i+1]=-2n;}return u;});
  const upper=zero();for(const [u,v]of cell.oriented)for(let i=0;i<17;i++)upper[i]+=cap.get(u)*F[v][i];
  // Compare 2D*(L-Q) against sum( (2cap_u - D F_u) F_v ).
  const left=zeroPoly(),right=zeroPoly();
  addProd(left,upper,one,2n);
  for(const[a,b]of edges)addProd(left,F[a],F[b],-D);
  for(const[u,v]of cell.oriented){const d=F[u].map(x=>-D*x);d[0]+=2n*cap.get(u);addProd(right,d,F[v],1n);}
  assert(left.every((x,i)=>x===right[i]),"quadratic coefficient identity");
  const expected=[];
  const row=(tag,aa,bb)=>({tag,a:aa.map(String),b:String(bb)});
  const im=ix.map(i=>BigInt((m>>i)&1));
  expected.push(row('mask_mass',im.map(x=>2n*x),1n),row('pivot_capacity',im.map((x,i)=>-2n*x-(i===j?2n:0n)),-1n));
  for(const [k,num]of cell.caps){const kk=F[k].slice(),u=BigInt(num);if(k===j)expected.push(row('pivot_upper',kk.slice(1).map(x=>D*x),2n*u-D*kk[0]));else{const aa=ix.map(i=>i===k?D:0n);expected.push(row('weight_upper',aa,u));}}
  expected.push(row('energy_upper',upper.slice(1).map(x=>25n*x),D-25n*upper[0]));
  const got=cell.rows.map(r=>row(r.tag,r.a.map(x=>BigInt(x)),BigInt(r.b)));
  assert(JSON.stringify(got)===JSON.stringify(expected),"the emitted inequalities differ from exact proof hypotheses");
  if(cell.witness){const w=cell.witness.numerators.map(BigInt),d=BigInt(cell.witness.denominator),mass=mask=>ix.reduce((s,i)=>s+(mask>>i&1?w[i]:0n),0n);
   assert(w.length===16&&d>0n&&w.every(v=>v>0n)&&mass(65535)===d,"witness positivity/normalization");
   assert(independent.every(M=>5n*mass(M)<2n*d)&&2n*mass(255)<=d&&mass(38144)<=mass(27136),"witness H1 domain");
   assert(w.every(v=>80n*v<17n*d)&&neighbor.some(M=>40000n*mass(M)>13601n*d),"witness bound residual");
   assert(25n*2n*edges.reduce((s,[a,b])=>s+w[a]*w[b],0n)>4n*d*d,"witness total Q");
   assert(C.every(C=>25n*(3n*mass(C.bad)+2n*mass(C.twin))>2n*d),"witness outside tested C5 region");
   assert(cell.rows.every(r=>r.a.reduce((s,x,i)=>s+BigInt(x)*w[i],0n)<=BigInt(r.b)*d),"witness does not satisfy certificate");
   withWitness++;
  }
 }
 return{checked_cells:obj.cells.length,exact_rational_witnesses:withWitness,edges:41,independent_sets:independent.length,induced_cycles:C.length,result:"Each stated conditional fixed-mask cell is valid by an exact polynomial identity and nonnegative products.",global_cover:false,lean_checked:false};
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

function makeSeparation(cfg,solveLP,margin=1e-5) {
 const n=16,ix=Array.from({length:16},(_,i)=>i),dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0),A=[],b=[];
 const push=(aa,bb,fuzz=0)=>{A.push(aa);b.push(bb-fuzz);};
 for(const m of cfg.maxInd)push(ix.map(i=>(m>>i)&1),.4,margin);
 push(ix.map(()=>1),1);push(ix.map(()=>-1),-1);push(ix.map(i=>i<8?1:0),.5,margin);push(ix.map(i=>((38144>>i)&1)-((27136>>i)&1)),0,margin);
 for(const j of ix){push(ix.map(i=>i===j?1:0),17/80,margin);push(ix.map(i=>i===j?-1:0),0,margin);}
 for(const C of cfg.cycles)push(ix.map(i=>-3*((C.bad>>i)&1)-2*((C.twin>>i)&1)),-.08,margin);
 function find(cells,seed,nodeLimit=100){
 const rand=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed+.5)/4294967296;};
 const v=Math.floor(rand()*16),ra=[...A,ix.map(i=>-((cfg.nb[v]>>i)&1))],rb=[...b,-13601/40000-margin];
 const obj=ix.map(()=>rand()-.5),stack=[{A:ra,b:rb,blocked:new Set(),depth:0}];let nodes=0;
 while(stack.length&&nodes<nodeLimit){const P=stack.pop();nodes++;const q=solveLP(P.A,P.b,obj);if(q.status!=="optimal")continue;
 const w=q.x;let hit=null;for(const z of cells){if(P.blocked.has(z.id))continue;if(z.rows.every(r=>dot(r.a,w)<=r.b+1e-8)){hit=z;break;}}
 if(!hit)return{w,v,nodes,depth:P.depth};
 const rows=hit.rows.map(r=>{const norm=Math.max(...r.a.map(Math.abs),1);return{a:r.a.map(x=>-x/norm),b:-r.b/norm-margin};});
 rows.sort((r,s)=>(dot(s.a,w)-s.b)-(dot(r.a,w)-r.b));
 for(const line of rows)stack.push({A:[...P.A,line.a],b:[...P.b,line.b],blocked:new Set([...P.blocked,hit.id]),depth:P.depth+1});
 }
 return{w:null,v,nodes,remaining:stack.length};
 }
 return find;
}

function grow(bank,cfg,iterations=20) {
 const verify=verifyCellFile,find=makeSeparation(cfg,solveLP,5e-5),solveMask=makePairEnumerator(cfg.edges);
 const added=[],search=[];
 for(let k=0;k<iterations;k++){const cells=[...bank.cells,...added],q=find(cells,17110+12871*k,100);if(!q.w){search.push({k,failedSearch:true,nodes:q.nodes});continue;}
  const denom=1000000000,aw=q.w.map(x=>Math.round(x*denom));aw[aw.indexOf(Math.max(...aw))]+=denom-aw.reduce((s,v)=>s+v,0);const ww=aw.map(x=>x/denom);
  const trulyOutside=cells.every(c=>c.rows.some(r=>r.a.reduce((s,a,i)=>s+BigInt(a)*BigInt(aw[i]),0n)>BigInt(r.b)*BigInt(denom)));
  if(!trulyOutside){search.push({k,failedRationalization:true});continue;}
  const mask=solveMask(ww,false),T=makeMaskTemplate(ww,mask.mask,mask.pivot,cfg.edges);
  if(!T){search.push({k,uncovered:true,noTemplate:true,q:mask.value,w:aw});continue;}
  const caps=T.caps.map(([i,x])=>[i,Math.round(x*10000)]),cell={id:cells.length,mask:T.mask,pivot:T.pivot,caps,oriented:T.oriented,rows:exactCellRows(T.mask,T.pivot,caps,T.oriented),witness:{denominator:denom,numerators:aw}};
  try{verify({...bank,cells:[cell]});}catch(e){search.push({k,error:String(e),q:mask.value});continue;}
  added.push(cell);search.push({k,uncovered:true,exactNewCell:cell.id,energy:mask.value,nodes:q.nodes,depth:q.depth});
 }
 return{added,search};
}
function graphConfig() {
 const ix=Array.from({length:16},(_,i)=>i),edges=[];for(const i of ix)for(let j=i+1;j<16;j++)if(literalAdj(i,j))edges.push([i,j]);
 const ind=new Set();for(let m=0;m<65536;m++)if(edges.every(([i,j])=>(m&((1<<i)|(1<<j)))!==((1<<i)|(1<<j))))ind.add(m);
 const maxInd=[...ind].filter(m=>ix.every(i=>(m>>i&1)||!ind.has(m|(1<<i))));
 const nb=ix.map(i=>ix.reduce((n,j)=>n+(literalAdj(i,j)?1<<j:0),0)),cycles=[];
 for(let m=0;m<65536;m++){const ids=ix.filter(i=>m>>i&1);if(ids.length!==5||!ids.every(i=>ids.filter(j=>literalAdj(i,j)).length===2))continue;let good=0;for(const i of ix)if(ids.filter(j=>literalAdj(i,j)).length===2)good|=1<<i;cycles.push({bad:65535^good,twin:good^m});}
 return{edges,maxInd,nb,cycles};
}
const fs=require("node:fs");
if(!process.argv[2]||!process.argv[3])throw Error("Usage: node grow_mask_cover.js input_cells.json output_cells.json [iterations]");
const bank=JSON.parse(fs.readFileSync(process.argv[2],"utf8"));
const result=grow(bank,graphConfig(),Number(process.argv[4]||20));
const full={...bank,cells:[...bank.cells,...result.added]};
const exact=verifyCellFile(full);
fs.writeFileSync(process.argv[3],JSON.stringify(full)+"\n");
process.stdout.write(JSON.stringify({exact,search:result.search,global_cover:false},null,2)+"\n");
