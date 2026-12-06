import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';

function checkJoint(poly,tri,facets,single,ledger987,candidate){
  const assert=(x,s)=>{if(!x)throw Error(s)},eq=(x,y)=>JSON.stringify(x)===JSON.stringify(y),dot=(x,y)=>x.reduce((s,v,i)=>s+BigInt(v)*BigInt(y[i]),0n),C=tri.simplices,V=poly.vertices,actions=single.actions;
  const prev=single.ids,more=ledger987.additional_whole_root_certificates.at(-1);assert(prev.length===22&&more.base_count===984&&ledger987.total_computational_coverage===987&&eq(more.roots,[204,205,685]),'bound ledger');
  const ids=prev.filter(i=>!more.roots.includes(i));assert(ids.length===19&&eq(ids,candidate.residual)&&candidate.base_commit==='8f79fa1da4aef96238d5523afa53b26fb758655a','residual inventory');
  const H=new Set(),report={pair_exclusions:0,pair_interiors:0,ordered_tuples:0,integer_duals:0,interior_points:0,dual_columns:0,strict_rows:0},observedKeys=Object.keys(candidate.table).map(Number).sort((a,b)=>a-b);assert(eq(ids,observedKeys),'source keys');
  function cut(A,z){const weights=typeof z==='number'?[[z,'1']]:z.c;assert(weights.length>0&&weights.every(([i,n])=>Number.isInteger(i)&&i>=0&&i<A.length&&/^[1-9][0-9]*$/.test(n)),'cut');for(let v=0;v<10;v++)assert(weights.reduce((s,[i,n])=>s+BigInt(n)*A[i][v],0n)<=0n,'exterior');}
  function interior(A,w){assert(w.length===10&&w.every(v=>Number.isSafeInteger(v)&&v>0),'strict barycentric');for(const row of A)assert(dot(row,w)>0n,'not inside');}
  for(const id of ids){const singleCases=single.table[id],leg=[],mats=[];for(let ai=0;ai<3;ai++){const g=actions[ai],P=C[id].map(k=>g.map(i=>V[k][i])),J=[],loc={};for(const dst of ids){const A=facets[dst].map(f=>P.map(v=>dot(f,v))),z=singleCases[ai][prev.indexOf(dst)];if(z.w){interior(A,z.w);J.push(dst);loc[dst]=A;report.pair_interiors++}else{cut(A,z);report.pair_exclusions++}}leg.push(J);mats.push(loc)}
   let visit=0;const sub=candidate.table[id];for(const a of leg[0])for(const b of leg[1])for(const c of leg[2]){const key=[a,b,c].join(','),z=sub[key],A=[...mats[0][a],...mats[1][b],...mats[2][c]];assert(z!==undefined,'tuple omitted');visit++;report.ordered_tuples++;if(z.w){interior(A,z.w);report.interior_points++;report.strict_rows+=A.length;H.add([...new Set([id,a,b,c])].sort((x,y)=>x-y).join(','))}else{cut(A,z);report.integer_duals++;report.dual_columns+=10}}
   assert(Object.keys(sub).length===visit,'unused tuples')}
  const edges=[...H].map(q=>q.split(',').map(Number)),small=Array.from({length:5},()=>0),mask=x=>1<<ids.indexOf(x);for(const e of edges)small[e.length]++;const M=edges.map(e=>e.reduce((s,x)=>s|mask(x),0));const all=new Set(edges.flat());assert(all.size===ids.length,'uncovered root case');
  const min=[],singles=edges.filter(x=>x.length===1).map(x=>x[0]).sort((a,b)=>a-b);let trials=0,failBelow=0;
  for(let size=0;!min.length&&size<=ids.length;size++){function enumerate(start,left,m,sel){if(!left){trials++;if(M.every(e=>(m&e)!==0))min.push(sel);return}for(let k=start;k+left<=ids.length;k++)enumerate(k+1,left-1,m|1<<k,[...sel,ids[k]])}enumerate(0,size,0,[]);if(!min.length)failBelow=trials;}
  return{base:987,residual:ids.length,...report,distinct_possible_root_sets:edges.length,sets_by_cardinality:small.slice(1),mandatory_singletons:singles,minimum_size:min[0].length,minimum_bases:min,lower_size_subsets_checked:failBelow,subsets_total:trials};
}

function get(p,h){const b=readFileSync(new URL(p,import.meta.url));const v=createHash('sha1').update('blob '+b.length+'\0').update(b).digest('hex');if(v!==h)throw Error('source identity '+p);return JSON.parse(b)}
const result=checkJoint(get('../polytope.json','147a8b576d5cbc480925b2a558ae83a712ed0213'),get('../triangulation.json','6d0564e4551d907108e911253a353e72c5e126cd'),get('../simplex-facet-forms.json','a237ba689b65acecc41546db4054c552ceeaf428'),get('../basis-984/incidence.json','043e2346dbbf7cbdbd936a624e5884271c86899d'),get('base-987.json','ca54bb5740bf044a40e80437cfd1163de42f8a43'),get('joint.json','48b8caf44240125e410a55d335fc03fc3f6edea5'));
if(JSON.stringify(result)!==JSON.stringify(get('receipt.json','73039254b9a5f360842d67bcce223aa4aef4ea85')))throw Error('receipt mismatch');
console.log(JSON.stringify(result,null,2));
