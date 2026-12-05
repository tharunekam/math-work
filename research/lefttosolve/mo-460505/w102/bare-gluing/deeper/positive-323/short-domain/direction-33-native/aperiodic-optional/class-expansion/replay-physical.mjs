import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {pathToFileURL} from 'node:url';
import assert from 'node:assert/strict';
import {ambientStart} from '../../ambient-pencils/verify-ambient.mjs';

export function expandExteriorClasses(g, state, points, hash){
 const N=g.N,owner=new Map(),groupSizes=new Map(),more=[],newP1=[],proven=new Set(points),fragments=new Set(),coded=[];
 for(const x of points){const j=2*N+x,c=state.K[j];if(state.flags[j])throw Error('Marked point already classified');if(!owner.has(c))owner.set(c,x);}
 let prev=-1;for(let i=0;i<state.K.length;i++){const c=state.K[i];if(!owner.has(c))continue;if(state.flags[i])throw Error('Known sign conflicts with new exterior class');
  groupSizes.set(c,(groupSizes.get(c)||0)+1);const f=Math.floor(i/N);fragments.add(f);if(f===2&&!proven.has(i%N))newP1.push(i%N);
  more.push(i);let z=i-prev-1;prev=i;while(z>=128){coded.push((z%128)+128);z=Math.floor(z/128);}coded.push(z);}
 const flags=state.flags.slice();for(const j of more)flags[j]=2;
 return {more,owner,summary:{additional_P1_seeds:points,classes:[...owner].map(([c,x])=>[c,x,groupSizes.get(c)]),number_of_classes:owner.size,
 physical_exteriors:more.length,number_of_affected_fragments:fragments.size,additional_P1_from_equalities:newP1,full_flags_sha256:hash(flags),
 ordered_new_exteriors_format:'unsigned base128 gaps; each new index is the previous index plus one plus the gap, starting with previous index -1',
 ordered_new_exteriors_base64:Buffer.from(coded).toString('base64')}};
}

export function physicalInput(directory,k){
 const {g,state}=ambientStart(directory,k),file=n=>JSON.parse(readFileSync(new URL(n,import.meta.url)));
 const census=file('../optional-census.json').results.find(r=>r.primary===k);
 const pts=[...census.self_proofs,...census.gluing_proofs].map(r=>r[0]).sort((a,b)=>a-b);
 const sha=b=>createHash('sha256').update(b).digest('hex');
 return {g,state,expansion:expandExteriorClasses(g,state,pts,sha)};
}
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
 const [inputs,which]=process.argv.slice(2),k=Number(which);
 if(!inputs||![1660,1664].includes(k))throw Error('Usage: node replay-physical.mjs INPUTS 1660|1664');
 const r=JSON.parse(readFileSync(new URL('primary-'+k+'-physical.json',import.meta.url)));
 const {expansion}=physicalInput(inputs,k);assert.deepEqual(expansion.summary,r.result);
 console.log(JSON.stringify({primary:k,classes:r.result.number_of_classes,physical:r.result.physical_exteriors,sha256:r.result.full_flags_sha256}));
}
