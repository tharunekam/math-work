import {readFileSync} from 'node:fs';
import {fileURLToPath} from 'node:url';
import {execFileSync} from 'node:child_process';
import {createHash} from 'node:crypto';
import {physicalAdj,exactPhysical,vHull} from './verify-pole-physical-skeleton.mjs';
import {poleOrderList,rankMod} from './verify-pole-extreme-fibers.mjs';
import {adaptiveCatalog,physicalTable} from './verify-pole-296-pyramids.mjs';

const here=name=>new URL(name,import.meta.url);
const read=name=>JSON.parse(readFileSync(here(name),'utf8'));
const hash=x=>createHash('sha256').update(x).digest('hex');
function check(b,msg){if(!b)throw Error(msg);}
const old=read('pole-298-facet-8-copositive.json');
const cert=read('pole-298-sharp-exchanges.json');
check(cert.representative===298&&cert.facet===8&&cert.geometry_u===63,'original representative');
check(cert.starting_certificate_sha256===hash(readFileSync(here('pole-298-facet-8-copositive.json'))),'starting certificate hash');
const baseline=JSON.parse(execFileSync(process.execPath,
  ['--max-old-space-size=240','--max-semi-space-size=4',fileURLToPath(here('verify-pole-298-facet-8.mjs'))],
  {encoding:'utf8'}));
check(baseline.included_generators===1263&&baseline.unordered_polarized_positions===798216,'copositive baseline');
const input=read('pole-physical-skeleton-input.json').find(x=>x.u===63);
const V=vHull(exactPhysical(63,input),{cap:60000}).V;
const graph=physicalAdj(), orders=poleOrderList(graph), options=adaptiveCatalog(graph,orders);
check(V.length===14367,'original generator count');
const sum=x=>x.reduce((a,b)=>a+b,0);
const W=V.map(sum);
const omitted=new Set(old.omitted);
const extras=old.synchronized.ids.concat(old.independent.map(x=>x.id));
const face=V.flatMap((v,i)=>v[8]===0?[i]:[]).concat(old.apex);
const ordinary=face.filter(i=>!omitted.has(i)&&!extras.includes(i));
const base=ordinary.concat(extras);
const total=BigInt(sum(old.mixture.map(x=>x[1])));
const d=BigInt(old.denominator);
const fixed=ordinary.map(id=>{
 const table=physicalTable(V[id],graph,orders,options).bytes;
 return old.mixture.map(([key])=>Array.from(table.subarray(16*key,16*key+16)));
});
const initialTickets=[];
for(let k=0;k<old.mixture.length;k++){
 const m=BigInt(old.mixture[k][1]);
 for(const [j,zs] of old.synchronized.partitions[k])
 for(const [a,z0] of old.independent[0].options[k])
 for(const [b,z1] of old.independent[1].options[k]){
  const halves=new Map(ordinary.map((id,i)=>[id,fixed[i][k]]));
  extras.forEach((id,i)=>halves.set(id,i<zs.length?zs[i]:i===zs.length?z0:z1));
  initialTickets.push({n:BigInt(j)*BigInt(a)*BigInt(b),d:total*d**3n*m**2n,halves});
 }
}
check(initialTickets.length===14,'original product probabilities');
function ax(z){return graph.map(mask=>z.reduce((a,x,i)=>a+(((mask>>i)&1)?x:0),0));}
function dot(a,b){const v=a.reduce((s,x,i)=>s+x*b[i],0);check(Number.isSafeInteger(v),'integer product range');return BigInt(v);}
const initial={ids:base,tickets:initialTickets,excluded:new Set,added:new Set};
function verify(parent,step){
 const removed=new Set(step.drop),added=step.added;
 check(removed.size===step.drop.length&&[...removed].every(i=>parent.ids.includes(i)),'original deletions');
 check(face.includes(added)&&!parent.ids.includes(added),'new generator');
 const ids=parent.ids.filter(i=>!removed.has(i));
 check(ids.length===step.parent_count&&hash(ids.join(','))===step.parent_sha256,'retained parent hash');
 const den=BigInt(step.denominator), totals=parent.tickets.map(()=>0n);
 check(den>0n,'distribution denominator');
 const tickets=step.new_tickets.map(([k,m,z])=>{
   const n=BigInt(m);
   check(Number.isInteger(k)&&k>=0&&k<parent.tickets.length&&n>0n,'refinement weight');
   check(Array.isArray(z)&&z.length===16&&z.every((v,i)=>Number.isSafeInteger(v)&&v>=0&&v<=2*V[added][i])&&sum(z)===W[added],'new physical half');
   const az=ax(z);
   check(25n*dot(z,az)<=4n*BigInt(W[added])**2n,'physical diagonal');
   totals[k]+=n;
   const halves=new Map(parent.tickets[k].halves);halves.set(added,z);
   return {n,d:den,halves,az};
 });
 for(let i=0;i<totals.length;i++)check(totals[i]*parent.tickets[i].d===den*parent.tickets[i].n,'original marginals');
 check(totals.reduce((a,b)=>a+b,0n)===den,'total probability');
 let least=null;
 for(const i of ids){
   const e=tickets.reduce((c,t)=>c+t.n*dot(t.halves.get(i),t.az),0n);
   const slack=4n*den*BigInt(W[i])*BigInt(W[added])-25n*e;
   check(slack>=0n,'negative new polarized entry for '+i+' and '+added);
   if(least===null||slack<least)least=slack;
 }
 check(String(least)===step.minimum_residual,'least integer residual');
 const retained=ids.concat(added),rank=rankMod(retained.map(i=>V[i]));
 check(rank===16,'physical cone dimension');
 const set=new Set(retained);
 return [{ids:retained,tickets},
 {added,retained:retained.length,original_omissions:base.filter(i=>!set.has(i)).length,sharp_additions:old.omitted.filter(i=>set.has(i)).length,tickets:tickets.length,positive_rank:rank,mixed_entries:ids.length,min_residual:String(least)}];
}

const growth=read('pole-298-inner-faces.json');let state=initial;const stages=[];for(const step of growth.extension){let result;[state,result]=verify(state,step);stages.push(result);}
check(state.ids.length===1265,'global cone count');const known=new Set(state.ids),rows=Array.from({length:16},(_,j)=>Array.from({length:16},(_,k)=>+(j===k))).concat(exactPhysical(63,input));
const children=[43,44,45,46].map(k=>{const ids=V.flatMap((v,i)=>v[8]===0&&v.reduce((a,x,j)=>a+x*rows[k][j],0)===0?[i]:[]).concat(541,11476);check(ids.every(i=>known.has(i))&&rankMod(ids.map(i=>V[i]))===16,'genuine child');return {facet:k,generators:ids.length,rank:16};});
const {ids,outcomes}=growth.simplex;const D=outcomes.reduce((s,a)=>s+BigInt(a[0]),0n);check(D===100n,'small weights');for(const [m,P] of outcomes){check(m>0&&P.length===ids.length,'assignment');for(let k=0;k<P.length;k++){const z=P[k],v=V[ids[k]];check(z.length===16&&z.every((a,k)=>Number.isSafeInteger(a)&&a>=0&&a<=2*v[k])&&sum(z)===sum(v),'half');}}let zeros=0,checks=0;for(let i=0;i<ids.length;i++)for(let j=0;j<=i;j++){const E=outcomes.reduce((s,[m,P])=>s+BigInt(m)*dot(P[i],ax(P[j])),0n),u=4n*D*BigInt(W[ids[i]])*BigInt(W[ids[j]])-25n*E;check(u>=0n,'physical coefficient');zeros+=+(u===0n);checks++;}const rank=rankMod(ids.map(i=>V[i]));check(rank===16,'simplex rank');console.log(JSON.stringify({retained:state.ids.length,omitted:face.filter(i=>!known.has(i)),children,stages,local_simplex:{rank,checks,zeros,denominator:String(D)}},null,2));
