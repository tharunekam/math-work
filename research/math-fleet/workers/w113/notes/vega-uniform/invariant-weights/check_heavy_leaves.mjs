import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';

function replayHeavy(rows,trace) {
 const kinds=[0,1,1,0,2,3,3,1,3,3,1,0,0],vertices=Array.from({length:13},(_,i)=>i);
 const edges=vertices.flatMap(i=>vertices.filter(j=>(rows[i]>>j)&1).map(j=>[i,j]));
 let offset=0;const detail=[];
 function visit(c,d){
  const node=offset,[op,i,j]=trace[offset++];
  if(op==='S'){
   const doubled=c.map(v=>v.map(k=>2*k)),mid=c[i].map((k,h)=>k+c[j][h]);
   visit(doubled.map((k,r)=>r===i?mid:k),2*d);visit(doubled.map((k,r)=>r===j?mid:k),2*d);return;
  }
  if(op!=='I')return;
  const m=i, u=c.map(v=>vertices.map((k)=>((m>>k)&1)*v[kinds[k]])),mass=u.map(v=>v.reduce((a,b)=>a+b,0));
  if(mass.some(M=>M<=0||2*M<d))throw Error('half mass');
  let tests=0;for(let r=0;r<4;r++)for(let s=0;s<4;s++) {
   let cost=0;for(const [a,b] of edges)cost+=u[r][a]*u[s][b];if(cost!==0)throw Error('mixed energy');tests++;
  }
  let boxes=0;for(let j=0;j<4;j++)for(const v of vertices){if(u[j][v]*d>2*mass[j]*c[j][kinds[v]])throw Error('box');boxes++;}
  detail.push({preorder_index:node,mask:m,denominator:d,independent_mass_numerators:mass,physical_coordinate_bounds:boxes,ordered_zero_cross_terms:tests});
 }
 visit([[1,0,0,0],[0,1,0,0],[0,0,4,0],[0,0,0,1]],4);
 if(offset!==5833||detail.length!==7||edges.length!==56)throw Error('incomplete');
 return {nodes:offset,heavy_leaves:detail.length,ordered_kernel_sums:detail.length*16,physical_coordinate_bounds:detail.length*52,original_directed_edges:edges.length,leaves:detail};
}

const read = name => readFileSync(new URL(name, import.meta.url),'utf8');
const sha = s => createHash('sha256').update(s).digest('hex');
const graph = read('../../c00-sharpness/C00PrimitiveGuard.lean');
const partition = read('subdivision.json');
if (sha(graph) !== '680f3e5fcf2698f80a6c54912f2a59456f084c0c6ee78410326302b82b34324b' || sha(partition) !== '29c1802d37dce14741e3fffefb8d62a832fd74b65dbceda581fed6efa7e4b45c') throw Error('original graph or partition');
const rows = [...graph.match(/def rowMask[\s\S]*?\| _ => 0/)[0].matchAll(/\| \d+ => (\d+)/g)].map(m => Number(m[1]));
const verdict = replayHeavy(rows,JSON.parse(partition));
if (JSON.stringify(verdict) !== JSON.stringify(JSON.parse(read('heavy-leaf-replay.json')))) throw Error('heavy leaf verdict');
console.log(JSON.stringify(verdict,null,2));
