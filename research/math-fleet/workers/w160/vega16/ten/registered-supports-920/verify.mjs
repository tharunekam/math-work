import fs from 'node:fs';
import path from 'node:path';
import {createHash} from 'node:crypto';

function verifySupports(graph,first,second,ten,poly){
 const assert=(v,m)=>{if(!v)throw Error(m)},pw=x=>{let n=0;while(x){x&=x-1;n++}return n};
 function edge(i,j){if(i<8&&j<8){const v=(8+j-i)%8;return 3<=v&&v<=5}if(i<8||j<8){if(j<8)[i,j]=[j,i];j-=8;return ([0,3].includes(j)&&i<3)||([4,1].includes(j)&&3<=i&&i<6)||([2,5].includes(j)&&6<=i)}i-=8;j-=8;return(i<6&&j<6&&((i+1)%6===j||(j+1)%6===i))||(i===6&&[0,4,2,7].includes(j))||(j===6&&[0,4,2,7].includes(i))||(i===7&&[3,1,5,6].includes(j))||(j===7&&[3,1,5,6].includes(i))}
 const vals=Array.from({length:16},(_,i)=>i),declared=Array.from({length:16},()=>Array(16).fill(false));for(const [i,j] of graph.edges)declared[i][j]=declared[j][i]=true;
 assert(vals.every(i=>vals.every(j=>edge(i,j)===declared[i][j])),"Vega16 adjacency");
 const target=poly.graphs.find(g=>g.key===poly.target);assert(target.key===735071281600&&JSON.stringify(ten.targetEdges)===JSON.stringify(target.edges),"ten-class adjacency");
 const sets=[first.maximal_homomorphic_masks,second.maximalHomomorphisms,ten.maximalHomomorphisms];let pairChecks=0,directedEdges=0;
 for(const {mask,phi} of ten.maximalHomomorphisms){assert(phi.length===16&&phi.every(c=>Number.isInteger(c)&&0<=c&&c<10),"map range");for(const i of vals)for(const j of vals){pairChecks++;if(!(mask>>i&1)||!(mask>>j&1)||!edge(i,j))continue;assert(target.edges.some(([a,b])=>(a===phi[i]&&b===phi[j])||(a===phi[j]&&b===phi[i])),"edge with no image");directedEdges++}}
 let total=0,oldCounts=[0,0],by={},residual={},cases=[];for(let mask=0;mask<65536;mask++){if(!(mask&255)||![[8,9],[11,12],[9,14],[12,15]].every(([i,j])=>(mask&(1<<i))||(mask&(1<<j))))continue;total++;
 const q=sets.map(group=>group.findIndex(row=>(row.mask&mask)===mask));if(q[0]>=0){oldCounts[0]++;continue}if(q[1]>=0){oldCounts[1]++;continue}
 const size=pw(mask);if(q[2]>=0){by[size]=(by[size]??0)+1;cases.push([mask,q[2]])}else residual[size]=(residual[size]??0)+1;}
 assert(total===25500&&oldCounts[0]===22920&&oldCounts[1]===893&&cases.length===920,"support census");
 assert(JSON.stringify(by)===JSON.stringify(ten.coveredBeyondBothTables)&&JSON.stringify(residual)===JSON.stringify(ten.remaining),"historical size counts");
 return{source_vertices:16,target_graph:target.key,prior_tables:oldCounts,coarsely_admissible:total,maps:ten.maximalHomomorphisms.length,
  ordered_vertex_pairs_checked:pairChecks,nonvacuous_ordered_edge_images:directedEdges,additional_supports:cases.length,by_positive_vertices:by,remaining_after_three_tables:total-oldCounts[0]-oldCounts[1]-cases.length,remaining_by_positive_vertices:residual,cases};
}

const base=process.argv[2];
if(!base)throw Error('Usage: node verify.mjs HISTORICAL_CHECKOUT');
const pins=JSON.parse(fs.readFileSync(new URL('sources.json',import.meta.url),'utf8'));
const get=(file,blob)=>{const bytes=fs.readFileSync(path.join(base,file));const sum=createHash('sha1').update('blob '+bytes.length).update(Uint8Array.of(0)).update(bytes).digest('hex');if(sum!==blob)throw Error(file);return JSON.parse(bytes.toString('utf8'))};
const source='research/math-fleet/workers/w160/vega16/';
const input=['graph-audit.json','support-homomorphisms.json','nine/support-extension.json','ten/support-extension.json'].map(n=>get(source+n,pins.source_files[source+n].git));
const poly=get(source+'ten/polytope.json',pins.inputs.polytope);
const result=verifySupports(...input,poly);
const saved=JSON.parse(fs.readFileSync(new URL('cases.json',import.meta.url),'utf8'));
if(JSON.stringify(result)!==JSON.stringify(saved))throw Error('Complete finite replay disagrees with saved cases');
console.log(JSON.stringify({...result,cases:result.cases.length},null,2));
