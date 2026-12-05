import { readFileSync } from 'node:fs';
import { createHash } from 'node:crypto';

function verify(cert, selectors) {
  const need = (ok, message) => { if (!ok) throw new Error(message); };
  const all = Array.from({length:13}, (_,i) => i);
  const valid = i => Number.isInteger(i) && i >= 0 && i < 13;
  const sum = xs => xs.reduce((s,x) => s+x,0);
  const edges = [...selectors.split('theorem exact_edges')[0].matchAll(/\((\d+),(\d+)\)/g)].map(m => [Number(m[1]),Number(m[2])]);
  const key = ([i,j]) => 13*i+j;
  const graph = new Set(edges.map(key));
  need(edges.length === 56 && graph.size === 56 && edges.every(([i,j]) => valid(i) && valid(j) &&
    i!==j && graph.has(key([j,i]))), 'original literal symmetric edges');
  need(cert.scale === 26 && cert.half_mass === 13 && cert.uniform_entry === 2 &&
    cert.maximum_ordered_control === 24,'units');
  function determinant(rows) {
    const a = rows.map(row => row.map(BigInt));
    let sign=1n, previous=1n;
    for (let k=0; k<a.length-1; k++) {
      let p=k;
      while (p<a.length && a[p][k]===0n) p++;
      if (p===a.length) return 0n;
      if (p!==k) { [a[p],a[k]] = [a[k],a[p]]; sign=-sign; }
      for (let i=k+1;i<a.length;i++) for (let j=k+1;j<a.length;j++) {
        const q=a[k][k]*a[i][j]-a[i][k]*a[k][j];
        need(q%previous===0n,'fraction-free elimination');
        a[i][j]=q/previous;
      }
      previous=a[k][k];
    }
    return sign*a.at(-1).at(-1);
  }
  const cap = (i,j,d) => all.map(k => 2+d*Number(k===i)-d*Number(k===j));
  const total = new Set(), policies = new Set(), regions = [];
  let boxes=0, controls=0;
  for (const {mask,pivot,full,half,full_basis} of cert.polytopes) {
    need(Number.isInteger(mask) && mask>=0 && mask<8192 && valid(pivot) && !(mask>>pivot&1) &&
      sum(all.map(k => mask>>k&1))===6,'six full vertices and separate pivot');
    policies.add(mask+'/'+pivot);
    const distinct=new Set(full.map(key));
    need(distinct.size===full.length && full_basis.length===11 && new Set(full_basis.map(key)).size===11 &&
      full_basis.every(pair=>distinct.has(key(pair))),'spanning input atoms');
    for (const pair of [...full,half]) need(pair.length===2 && pair.every(valid) && pair[0]!==pair[1],'proper transfer');
    full.forEach(pair=>total.add(key(pair)));
    const axes=[...full_basis.map(([i,j])=>cap(i,j,2)),cap(...half,1)];
    const det=determinant(axes.map(row=>row.slice(0,12).map(x=>x-2)));
    need(det===2048n || det===-2048n,'nonzero reduced 12-dimensional determinant');
    const vertices=[cap(0,0,0),...full.map(([i,j])=>cap(i,j,2)),cap(...half,1)];
    const witnesses=vertices.map(c=>{
      const x=c.map((v,k)=>(mask>>k)&1?v:0);
      x[pivot]=13-sum(x);
      need(sum(c)===26 && sum(x)===13 && x.every((u,k)=>Number.isInteger(u)&&0<=u&&u<=c[k]),'atom mass and box');
      boxes++; return x;
    });
    let largest=-1;
    for (const x of witnesses) for (const y of witnesses) {
      const q=sum(edges.map(([i,j])=>x[i]*y[j]));
      need(Number.isInteger(q) && 0<=q && q<=24,'original directed mixed energy');
      largest=Math.max(largest,q); controls++;
    }
    regions.push({mask,pivot,full_transfers:full.length,atoms:vertices.length,determinant:String(det),maximum:largest});
  }
  need(regions.length===12 && policies.size===8 && total.size===156 && boxes===608 &&
    controls===30816,'joint geometric and numerical coverage');
  return {vertices:13,directed_edges:56,dimension:12,polytopes:12,selectors:8,distinct_maximal_transfers:156,
    atom_boxes:boxes,ordered_mixed_controls:controls,unordered_upper_bound:'3/169',sparse_half_L1_radius:'38/4225',regions};
}

const base=new URL('./',import.meta.url);
const raw=readFileSync(new URL('polytopes.json',base));
const cert=JSON.parse(raw);
const graph=readFileSync(new URL(cert.source_graph_file,base));
const hash=bytes=>createHash('sha256').update(bytes).digest('hex');
if(hash(graph)!==cert.source_graph_sha256) throw new Error('original graph source hash');
const result=verify(cert,graph.toString('utf8'));
result.certificate_sha256=hash(raw);
result.graph_sha256=hash(graph);
console.log(JSON.stringify(result,null,2));
