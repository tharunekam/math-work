import { readFileSync } from 'node:fs';
import { gunzipSync } from 'node:zlib';
import { createHash } from 'node:crypto';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import { physicalAdj, exactPhysical, vHull } from './verify-pole-physical-skeleton.mjs';
import { poleOrderList } from './verify-pole-extreme-fibers.mjs';
import { adaptiveCatalog, physicalTable } from './verify-pole-296-pyramids.mjs';

const file = name => new URL(name,import.meta.url);
const read = name => JSON.parse(readFileSync(file(name)));
const unzip = name => JSON.parse(gunzipSync(readFileSync(file(name))));
function check(ok,why){if(!ok)throw Error(why);}
const proofs=process.argv.slice(2).map(unzip);
for(const p of proofs)check(createHash('sha256').update(readFileSync(file(p.physical))).digest('hex')===p.sha256,'physical source checksum');
const earlier=proofs.length?'verify-pole-298-subdivisions.mjs':'verify-pole-298-inner-faces.mjs';
const earlierOutput=JSON.parse(execFileSync(process.execPath,['--max-old-space-size=235','--max-semi-space-size=4',fileURLToPath(file(earlier)),...proofs.map(p=>p.physical)],{encoding:'utf8'}));
const raw=read('pole-physical-skeleton-input.json').find(x=>x.u===63),priceRows=exactPhysical(63,raw),V=vHull(priceRows).V,graph=physicalAdj();
const forms=Array.from({length:16},(_,i)=>Array.from({length:16},(_,j)=>+(i===j))).concat(priceRows);
const add=a=>a.reduce((s,b)=>s+b,0),dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0),W=V.map(add),sorted=a=>[...a].sort((i,j)=>i-j);
const ax=z=>graph.map(r=>z.reduce((s,x,k)=>s+((r>>k)&1)*x,0));
function energy(z,a){const t=dot(z,a);check(Number.isSafeInteger(t),'exact integer physical cost');return BigInt(t);}
function half(i,z){check(z.length===16&&z.every((x,j)=>Number.isSafeInteger(x)&&x>=0&&x<=2*V[i][j])&&add(z)===W[i],'true original half');return {z,a:ax(z)};}
const contained=(a,b)=>a.every(i=>b.includes(i));
function balanced(ids){
  if(!ids.length)return true;
  let mask=0;for(const i of ids)for(let k=0;k<16;k++)if(V[i][k]>0)mask|=1<<k;
  const bag=new Map();for(let k=0;k<16;k++)if((mask>>k)&1){const n=graph[k]&mask;if(!bag.has(n))bag.set(n,[]);bag.get(n).push(k);}
  const classes=[...bag.values()];if(classes.length!==5)return false;
  const edges=classes.map(c=>classes.map(b=>(graph[c[0]]>>b[0])&1));
  if(edges.some((r,i)=>r[i]||add(r)!==2))return false;
  for(const [i,c]of classes.entries())for(const [j,b]of classes.entries())for(const u of c)for(const v of b)if(((graph[u]>>v)&1)!==edges[i][j])return false;
  return ids.every(i=>classes.every(c=>5*add(c.map(k=>V[i][k]))===W[i]));
}
function maximalCliques(ids,zero){
  const N=new Map(ids.map(i=>[i,new Set(ids.filter(j=>j!==i&&zero(i,j)))]));const output=[];
  function visit(current,possible,excluded){
    if(!possible.length&&!excluded.length){output.push(sorted(current));return;}
    const pivot=[...possible,...excluded].reduce((v,u)=>v===null||possible.filter(w=>N.get(u).has(w)).length>possible.filter(w=>N.get(v).has(w)).length?u:v,null);
    for(const v of possible.filter(i=>!N.get(pivot).has(i))){visit(current.concat(v),possible.filter(j=>N.get(v).has(j)),excluded.filter(j=>N.get(v).has(j)));possible=possible.filter(j=>j!==v);excluded=excluded.concat(v);}
  }
  if(ids.length)visit([],ids.slice(),[]);return output;
}
const old=read('pole-298-facet-8-copositive.json'),extension=read('pole-298-inner-faces.json').extension;
const extra=old.synchronized.ids.concat(old.independent.map(x=>x.id)),face=V.flatMap((v,i)=>v[8]===0?[i]:[]).concat(541);
const ordinary=face.filter(i=>!extra.includes(i)&&!old.omitted.includes(i));let ids=ordinary.concat(extra);
const order=poleOrderList(graph),config=adaptiveCatalog(graph,order);
const bank=ordinary.map(i=>{const a=physicalTable(V[i],graph,order,config).bytes;return old.mixture.map(([key])=>half(i,Array.from(a.subarray(16*key,16*key+16))));});
let laws=[];for(let t=0;t<old.mixture.length;t++)for(const [,group] of old.synchronized.partitions[t])for(const [,a] of old.independent[0].options[t])for(const [,b]of old.independent[1].options[t]){
  const map=new Map(ordinary.map((i,j)=>[i,bank[j][t]]));extra.forEach((i,k)=>map.set(i,half(i,k<group.length?group[k]:k===group.length?a:b)));laws.push({map});
}
for(const s of extension){ids=ids.filter(i=>!s.drop.includes(i)).concat(s.added);laws=s.new_tickets.map(([t,m,z])=>{const map=new Map(laws[t].map);map.set(s.added,half(s.added,z));return {map,m:BigInt(m)};});}
const den=laws.reduce((a,t)=>a+t.m,0n);
function parentResidual(i,j){return 4n*den*BigInt(W[i])*BigInt(W[j])-25n*laws.reduce((a,t)=>a+t.m*energy(t.map.get(i).z,t.map.get(j).a),0n);}
const Z=ids.filter(i=>{const d=parentResidual(i,i);check(d>=0n,'parent diagonal');return d===0n;});
const changed=new Set(extension.map(s=>s.added));
for(const b of old.negative_components){for(const i of b.ids)if(!changed.has(i))check(!Z.includes(i),'retained positive definite block has positive diagonals');}
// The checked parent gives a positive-definite comparison on each old negative block.
// Removing any original vertex leaves a positive-definite principal submatrix. Reinserted
// vertices have no negative residual against an extant vertex, by the checked extension laws.
function determinant(a){
  if(!a.length)return 1n;
  if(a.length===1)return a[0][0];
  return a[0].reduce((sum,k,j)=>!k?sum:sum+(j%2?-k:k)*determinant(a.slice(1).map(r=>r.filter((_,i)=>i!==j))),0n);
}
const block=old.negative_components.find(c=>c.ids.includes(11476)).ids;
check(block.every(i=>!changed.has(i)),'unmodified inner-apex block');
const matrix=block.map((i,a)=>block.map((j,b)=>{const r=parentResidual(i,j);return a===b||r<0n?r:0n;}));
const innerAt=block.indexOf(11476),minor=matrix.filter((_,i)=>i!==innerAt).map(row=>row.filter((_,i)=>i!==innerAt));
const schurNumerator=determinant(matrix),schurDenominator=200n*den*determinant(minor);
check(schurNumerator>0n&&schurDenominator>0n&&schurNumerator*9584400571425n===schurDenominator*1837629571868n&&16n*schurNumerator>3n*schurDenominator,'exact inward Schur gap');
check([43,44,45,46].every((k,j)=>dot(forms[k],V[11476])===1&&dot(forms[k],V[541])===[2,6,8,0][j]),'true inward coefficients');
const roots=maximalCliques(Z,(i,j)=>{const d=parentResidual(i,j);check(d>=0n,'zero-diagonal cross');return d===0n;});
check(Z.length===13&&roots.length===5&&roots.every(balanced),'complete equality locus on the 1265-ray parent');
check(roots.map(r=>r.length).sort().join()==='2,2,4,4,4','three four-ray and two two-ray components');
for(const cell of roots){
  check(cell.every(i=>W[i]===W[cell[0]]),'equal ray totals within each normalized piece');
  if(cell.length===2){check(V[cell[0]].some((v,j)=>v!==V[cell[1]][j]),'positive segment length');continue;}
  let shape=false;
  for(let opp=1;opp<4;opp++){
    const [u,v]=cell.filter((_,j)=>j!==0&&j!==opp);
    if(!V[cell[0]].every((b,j)=>b+V[cell[opp]][j]===V[u][j]+V[v][j])) continue;
    const x=V[u].map((b,j)=>b-V[cell[0]][j]), y=V[v].map((b,j)=>b-V[cell[0]][j]);
    if(x.some((a,j)=>y.some((b,k)=>a*b!==x[k]*y[j])))shape=true;
  }
  check(shape,'nondegenerate original parallelogram');
}
// Stability uses normalized generator coefficients x_i = lambda_i M_i. Round each
// reciprocal quadratic budget upwards to 1/10000 before adding, entirely in integers.
const blocked=new Set(old.negative_components.flatMap(c=>c.ids));
const ceilDiv=(p,q)=>{check(p>=0n&&q>0n,'positive budget denominator');return (p+q-1n)/q;};
let upper10000=0n,zeroPairTight=false,apexPairTight=false;
const singletonBudgets=[];
for(const i of ids){
  const m=BigInt(W[i]),d=parentResidual(i,i);
  const ap=parentResidual(541,i),prod=den*BigInt(W[541])*m;
  check(27n*ap>=8n*prod,'all original normalized comparisons at the outer apex');
  if(i!==541&&27n*ap===8n*prod)apexPairTight=true;
  if(!blocked.has(i)&&d>0n){const budget=ceilDiv(10000n*den*m*m,d);upper10000+=budget;singletonBudgets.push(budget);}
}
check(apexPairTight&&27n*parentResidual(541,541)===16n*den*BigInt(W[541])**2n,'sharp linear apex budget');
singletonBudgets.sort((a,b)=>a>b?-1:a<b?1:0);
let budgets=Array.from({length:17},(_,k)=>singletonBudgets.slice(0,k).reduce((s,c)=>s+c,0n));
for(const family of old.negative_components){
  const indices=family.ids,Wb=indices.map(i=>BigInt(W[i]));
  const h=indices.map((i,a)=>indices.map((j,b)=>{const r=parentResidual(i,j);return a===b||r<0n?r:0n;}));
  for(let j=1;j<=indices.length;j++)check(determinant(h.slice(0,j).map(r=>r.slice(0,j)))>0n,'final positive-definite component');
  const border=h.map((r,i)=>r.concat([Wb[i]])).concat([Wb.concat([0n])]);
  upper10000+=ceilDiv(-10000n*den*determinant(border),determinant(h));
  const bestByCount=Array(indices.length+1).fill(0n);
  for(let bits=1;bits<2**indices.length;bits++){
    const active=indices.flatMap((_,i)=>(bits>>i)&1?[i]:[]),size=active.length;
    const minor=active.map(i=>active.map(j=>h[i][j])),mass=active.map(i=>Wb[i]);
    const pad=minor.map((row,k)=>row.concat([mass[k]])).concat([mass.concat([0n])]);
    const upper=ceilDiv(-10000n*den*determinant(pad),determinant(minor));
    if(upper>bestByCount[size])bestByCount[size]=upper;
  }
  const prev=budgets;
  budgets=prev.map((_,k)=>bestByCount.slice(0,k+1).reduce((best,v,j)=>v+prev[k-j]>best?v+prev[k-j]:best,0n));
}
for(const i of Z)for(const j of Z)if(i<j){
  const c=parentResidual(i,j);if(c===0n)continue;
  const prod=den*BigInt(W[i])*BigInt(W[j]);check(12n*c>=prod,'sharp-ray positive-product floor');
  if(12n*c===prod)zeroPairTight=true;
}
check(zeroPairTight&&upper10000<=20520000n,'original stability constants');
let totalBudget=0n;
for(let nSharp=0;nSharp<=13;nSharp++){
  const discarded=Math.min(11,Math.max(0,nSharp-1));
  const proposed=budgets[16-nSharp]+60000n*BigInt(discarded);
  if(proposed>totalBudget)totalBudget=proposed;
}
check(totalBudget<=1260000n,'all sixteen-ray support budgets');
let diameterTight=false;
for(const i of ids)for(const j of Z){
  const cross=V[i].reduce((sum,x,k)=>sum+Math.abs(x*W[j]-V[j][k]*W[i]),0),prod=W[i]*W[j];
  check(Number.isSafeInteger(20*cross)&&20*cross<=31*prod,'source-site L1 transport diameter');
  if(20*cross===31*prod)diameterTight=true;
}
check(diameterTight,'attained source-site diameter');
const known=new Set();const output=[];
while(proofs.length){
  const ix=proofs.findIndex(pr=>{const dep=new Set();function walk(t){if(t[0]==='k'&&t.length>1)dep.add(t[1]);else if(t[0]!=='p'&&t[0]!=='k')for(const [,c]of t[1])walk(c);}walk(unzip(pr.physical).tree);return [...dep].every(f=>known.has(f));});
  check(ix>=0,'positive source dependencies');const pr=proofs.splice(ix,1)[0],p=unzip(pr.physical);
  const selectors=new Map(Object.entries(p.controls).map(([i,opts])=>[Number(i),opts.map(z=>half(Number(i),z))]));
  const allSets=new Map(roots.map(a=>[a.join(),a]));let regions=0;
  function scan(base,apices,t){
    if(t[0]==='k'){check(t.length===1||known.has(t[1]),'inherited equality theorem');return;}
    if(t[0]!=='p'){for(const [j,c]of t[1])scan(base.filter(i=>dot(forms[j],V[i])===0),apices.concat(t[0]),c);return;}
    const here=sorted(base.concat(apices)),table=p.leaves[t[1]].map(([m,z])=>[BigInt(m),new Map(here.map((i,j)=>[i,selectors.get(i)[z[j]]]))]);
    const D=table.reduce((s,[m])=>s+m,0n);function residual(i,j){return 4n*D*BigInt(W[i])*BigInt(W[j])-25n*table.reduce((s,[m,x])=>s+m*energy(x.get(i).z,x.get(j).a),0n);}
    const zero=here.filter(i=>residual(i,i)===0n);for(const k of maximalCliques(zero,(i,j)=>residual(i,j)===0n))allSets.set(k.join(),k);regions++;
  }
  scan(V.flatMap((v,i)=>v[8]===0&&dot(forms[p.inner_facet],v)===0?[i]:[]),p.root_apices,p.tree);
  const sets=[...allSets.values()],max=sets.filter(x=>!sets.some(y=>x.length<y.length&&contained(x,y)));
  const controls=new Map(pr.positive_controls.map(r=>[r.ids.join(),r]));const reached=new Set(),visited=new Set();
  function descend(K){const key=K.join();if(visited.has(key))return;visited.add(key);if(balanced(K)||roots.some(R=>contained(K,R)))return;
    const r=controls.get(key);check(r&&r.selector.length===K.length,'missing physical equality exclusion');reached.add(key);
    const h=K.map((i,j)=>half(i,r.selector[j]));const Q=h.map((a,i)=>h.map((b,j)=>4n*BigInt(W[K[i]])*BigInt(W[K[j]])-25n*energy(a.z,b.a)));
    check(Q.every(row=>row.every(x=>x>=0n)),'one-ticket quadratic inequality');
    if(r.positive_vertices){check(r.positive_vertices.length>0&&r.positive_vertices.every(i=>K.includes(i)&&Q[K.indexOf(i)][K.indexOf(i)]>0n),'strict quadratic diagonals');descend(K.filter(i=>!r.positive_vertices.includes(i)));}
    else{const [i,j]=r.positive_pair;check(i!==j&&K.includes(i)&&K.includes(j)&&Q[K.indexOf(i)][K.indexOf(j)]>0n,'strict physical mixed product');descend(K.filter(x=>x!==i));descend(K.filter(x=>x!==j));}
  }
  max.forEach(descend);check(reached.size===controls.size,'every supplied control used');known.add(p.inner_facet);
  output.push({facet:p.inner_facet,physical_regions:regions,maximal_candidate_sets:max.length,checked_positive_laws:reached.size,complete_balanced_pentagons:true});
}
console.log(JSON.stringify({parent_generators:ids.length,reciprocal_budget_upper_10000:String(upper10000),sixteen_ray_budget_upper_10000:String(totalBudget),diameter:'31/20',normalized_L1_gap_denominator:60543,linear_w8_gap:'4/135',inner_apex_gap:'1837629571868/9584400571425',zero_diagonal_ids:Z,maximal_parent_cliques:roots,regions:output,upstream_replay:earlierOutput},null,2));
