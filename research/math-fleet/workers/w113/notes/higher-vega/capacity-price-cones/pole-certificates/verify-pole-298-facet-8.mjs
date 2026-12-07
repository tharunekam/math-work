import fs from 'node:fs';
import {physicalAdj,exactPhysical,vHull} from './verify-pole-physical-skeleton.mjs';
import {poleOrderList,rankMod} from './verify-pole-extreme-fibers.mjs';
import {adaptiveCatalog,physicalTable} from './verify-pole-296-pyramids.mjs';

function certifyCopositive(original,adj,ord,opts,physicalTable,rankMod,p){
const V=original,W=V.map(w=>w.reduce((a,b)=>a+b,0));
const check=(test,why)=>{if(!test)throw Error(why);};
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
check(V.length===14367&&p.representative===298&&p.facet===8&&p.apex===541,'source cone');
const face=V.map((w,i)=>w[8]===0?i:-1).filter(i=>i>=0);
check(face.length===1270&&V[p.apex][8]>0&&rankMod(face.map(i=>V[i]))===15,'facet');
const all=face.concat(p.apex),omitted=new Set(p.omitted),special=p.synchronized.ids.concat(p.independent.map(x=>x.id)),exceptions=new Set(special.concat(p.omitted));
check(omitted.size===8&&exceptions.size===18&&special.length===10&&[...exceptions].every(i=>all.includes(i)),'marked generators');
const base=all.filter(i=>!exceptions.has(i)),kept=all.filter(i=>!omitted.has(i));
check(base.length===1253&&kept.length===1263&&rankMod(kept.map(i=>V[i]))===16,'retained rank');
const kmax=p.mixture.length,mu=p.mixture.map(([,m])=>m),M=mu.reduce((a,b)=>a+b),d=p.denominator;
check(same(mu,[1,1,2,1,1,2,1])&&d===252,'policy weights');
function feasible(z,id){check(z.length===16&&z.every((v,j)=>Number.isSafeInteger(v)&&v>=0&&v<=2*V[id][j])&&z.reduce((a,b)=>a+b,0)===W[id],'infeasible half');}
const price=z=>adj.map(mask=>z.reduce((a,v,j)=>a+v*((mask>>j)&1),0));
const dot=(x,y)=>x.reduce((s,v,j)=>s+v*y[j],0);
const energy=(z,y)=>dot(z,price(y));
const data=base.map(i=>{const h=physicalTable(V[i],adj,ord,opts).bytes;
  const halves=p.mixture.map(([key])=>h.subarray(key*16,key*16+16)); halves.forEach(z=>feasible(z,i));return {z:halves,az:halves.map(price)};});
const residual=(a,b)=>{let c=0;for(let k=0;k<kmax;k++)c+=mu[k]*dot(data[a].z[k],data[b].az[k]);const r=4*M*W[base[a]]*W[base[b]]-25*c;check(Number.isSafeInteger(r),'base integer range');return r;};
const neighbors=new Map;let negative=0;for(let a=0;a<base.length;a++)for(let b=0;b<=a;b++){const r=residual(a,b);if(r<0){check(a!==b,'negative diagonal');negative++;for(const [v,u]of [[a,b],[b,a]]){if(!neighbors.has(v))neighbors.set(v,[]);neighbors.get(v).push(u);}}}
check(negative===17&&neighbors.size===21,'negative edge graph');
function det(matrix){const a=matrix.map(r=>r.map(BigInt));let pivot=1n,sign=1n;for(let i=0;i<a.length-1;i++){let k=i;while(k<a.length&&!a[k][i])k++;if(k===a.length)return 0n;if(k!==i){[a[i],a[k]]=[a[k],a[i]];sign=-sign;}for(let j=i+1;j<a.length;j++)for(let l=i+1;l<a.length;l++)a[j][l]=(a[j][l]*a[i][i]-a[j][i]*a[i][l])/pivot;pivot=a[i][i];}return sign*a.at(-1).at(-1);}
const reached=new Set;for(const block of p.negative_components){const ids=block.ids.map(i=>base.indexOf(i)),mapped=new Set(ids);check(ids.every(i=>i>=0&&neighbors.has(i)&&!reached.has(i)&&neighbors.get(i).every(j=>mapped.has(j))),'negative component');ids.forEach(i=>reached.add(i));const comparison=ids.map(i=>ids.map(j=>i===j?residual(i,i):Math.min(0,residual(i,j))));const signs=ids.map((_,i)=>det(comparison.slice(0,i+1).map(r=>r.slice(0,i+1))));check(signs.every(x=>x>0n)&&same(signs.map(String),block.leading_minors),'Sylvester determinants');}
check(reached.size===neighbors.size,'uncovered negative coefficient');
const joint=p.synchronized,mean=new Map(special.map(i=>[i,mu.map(()=>Array(16).fill(0))]));let tickets=0;
for(let k=0;k<kmax;k++){const part=joint.partitions[k];check(part.reduce((s,[u])=>s+u,0)===d*mu[k],'synchronized weights');for(const [u,zs]of part){check(Number.isSafeInteger(u)&&u>0&&zs.length===joint.ids.length,'joint option');tickets++;zs.forEach((z,a)=>{const i=joint.ids[a];feasible(z,i);for(let b=0;b<zs.length;b++)check(25*energy(z,zs[b])<=4*W[i]*W[joint.ids[b]],'synchronized C5');for(let j=0;j<16;j++)mean.get(i)[k][j]+=u*z[j];});}}
for(const {id,options}of p.independent){check(options.length===kmax,'independent options');for(let k=0;k<kmax;k++){check(options[k].reduce((s,[u])=>s+u,0)===d*mu[k],'independent weights');for(const [u,z]of options[k]){check(Number.isSafeInteger(u)&&u>0,'option multiplicity');feasible(z,id);check(25*energy(z,z)<=4*W[id]**2,'independent diagonal');for(let j=0;j<16;j++)mean.get(id)[k][j]+=u*z[j];}}}
let minBase=Infinity,minIndependent=Infinity;for(const id of special){for(let a=0;a<base.length;a++){let c=0;for(let k=0;k<kmax;k++)c+=dot(mean.get(id)[k],data[a].az[k]);const r=4*M*d*W[id]*W[base[a]]-25*c;check(Number.isSafeInteger(r)&&r>=0,'base-to-marked coefficient');minBase=Math.min(minBase,r);}}
for(let a=0;a<special.length;a++)for(let b=0;b<a;b++){const i=special[a],j=special[b];if(joint.ids.includes(i)&&joint.ids.includes(j))continue;let c=0;for(let k=0;k<kmax;k++)c+=(2/mu[k])*energy(mean.get(i)[k],mean.get(j)[k]);const r=8*M*d*d*W[i]*W[j]-25*c;check(Number.isSafeInteger(r)&&r>=0,'independent pair');minIndependent=Math.min(minIndependent,r);}
return {representative:298,facet:8,source_facet_cone_generators:all.length,included_generators:kept.length,omitted_generators:[...omitted],projective_dimension:15,unordered_polarized_positions:kept.length*(kept.length+1)/2,negative_entries:negative,comparison_matrix_orders:p.negative_components.map(b=>b.ids.length),synchronized_C5_generators:joint.ids.length,synchronized_weighted_options:tickets,independent_marked_generators:p.independent.length,minimum_base_to_marked_integer_residual:minBase,minimum_independent_pair_integer_residual:minIndependent};
}
const read=name=>JSON.parse(fs.readFileSync(new URL(name,import.meta.url),'utf8'));
const input=read('pole-physical-skeleton-input.json').find(x=>x.u===63);
const vertices=vHull(exactPhysical(63,input),{cap:60000}).V;
const graph=physicalAdj(),orders=poleOrderList(graph),options=adaptiveCatalog(graph,orders);
const proof=read('pole-298-facet-8-copositive.json');
console.log(JSON.stringify(certifyCopositive(vertices,graph,orders,options,physicalTable,rankMod,proof),null,2));
