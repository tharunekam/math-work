import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';

const raw=readFileSync(new URL('./faces.json',import.meta.url));
if(createHash('sha256').update(raw).digest('hex')!=='b37dfcf15c55665de1e3d75615d98e44e5e6e95ce1bf5d85ec0bae5f6a42c07e')
  throw Error('the source minimizing-component classification changed');
const reports=JSON.parse(raw),vertices=Array.from({length:13},(_,i)=>i);
const all=(1<<13)-1,bit=i=>1<<i,elements=mask=>vertices.filter(i=>mask&bit(i));
const assert=(condition,why)=>{if(!condition)throw Error(why);};
const faceKey=(full,free)=>full+'|'+free;

function componentSymmetries(masks,reports) {
  const edge=(i,j)=>Boolean(masks[i]&bit(j));
  const degree=vertices.map(i=>elements(masks[i]).length);
  const signatures=vertices.map(i=>elements(masks[i]).map(j=>degree[j]).sort().join(','));
  const permutations=[], partial=vertices.map(()=>-1), used=vertices.map(()=>false);
  function extend(size) {
    if(size===vertices.length){permutations.push(partial.slice());return;}
    let next=-1,legal=null;
    for(const i of vertices) {
      if(partial[i]!==-1)continue;
      const available=vertices.filter(j=>!used[j] && signatures[j]===signatures[i]
        && vertices.every(k=>partial[k]===-1 || edge(i,k)===edge(j,partial[k])));
      if(legal===null || available.length<legal.length){next=i;legal=available;}
    }
    for(const j of legal){partial[next]=j;used[j]=true;extend(size+1);used[j]=false;partial[next]=-1;}
  }
  extend(0);
  const apply=(mask,permutation)=>elements(mask).reduce((r,i)=>r|bit(permutation[i]),0);
  const groups={};
  for(const tag of ['uniform','regular']){
    const data=reports[tag], group=permutations.filter(p=>vertices.every(i=>data.weights[i]===data.weights[p[i]]));
    const components=data.segments.map(f=>({full:f.full_mask,free:f.free_vertices.reduce((s,i)=>s|bit(i),0),dimension:1}));
    for(const id of data.isolated_endpoint_ids){
      const v=data.minimizing_endpoints[id];components.push({full:v.full_mask,free:bit(v.pivot),dimension:0});
    }
    const remaining=new Map(components.map(s=>[faceKey(s.full,s.free),s]));
    const orbits=[];
    while(remaining.size){
      const rep=remaining.values().next().value;
      const members=new Set(group.map(p=>faceKey(apply(rep.full,p),apply(rep.free,p))));
      for(const key of members){assert(remaining.has(key),'symmetry failed on a previously distinct component');remaining.delete(key);}
      orbits.push({dimension:rep.dimension,representative:rep,orbit_size:members.size,members:[...members].sort()});
    }
    groups[tag]={capacity_preserving_automorphisms:group.length,orbits};
  }
  assert(permutations.length===8 && groups.regular.capacity_preserving_automorphisms===8,'unanticipated graph group');
  const reg=groups.regular.orbits;
  assert(reg.length===2 && reg.every(o=>o.orbit_size===4),'wrong regular quotient');
  for(let k=0;k<2;k++)for(const key of reg[k].members){
    const [full,free]=key.split('|').map(Number);
    assert(reg[1-k].members.includes(faceKey(all^(full|free),free)),'complement does not exchange the regular orbits');
  }
  return {format:1,vertex_permutations:permutations,components:groups,regular_complement_exchanges_orbits:true};
}
const result=componentSymmetries(reports.row_masks,reports);
result.input_sources=reports.input_sources;
process.stdout.write(JSON.stringify(result,null,2)+'\n');
