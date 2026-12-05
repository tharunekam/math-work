import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';

function verifyProfile(guard, data) {
  function requireFact(condition, message) { if (!condition) throw Error(message); }
  const rowTable=guard.match(/def rowMask[\s\S]*?\| _ => 0/)[0];
  const rows=[...rowTable.matchAll(/\| (\d+) => (\d+)/g)].map((m,i)=>{
    requireFact(Number(m[1])===i,'original row index'); return Number(m[2]);
  });
  const q=data.center_numerators, inv=data.inverse_times_twelve;
  const V=Array.from({length:13},(_,i)=>i), all=8191;
  const sum=xs=>xs.reduce((a,b)=>a+b,0), bit=(m,i)=>(m>>i)&1;
  const verts=m=>V.filter(i=>bit(m,i)), dot=(a,b)=>sum(a.map((x,i)=>x*b[i]));
  const mass=(w,m)=>sum(verts(m).map(i=>w[i]));
  const neigh=m=>verts(m).reduce((a,i)=>a|rows[i],0);
  const independent=m=>verts(m).every(i=>(m&rows[i])===0);
  const sets=Array.from({length:8192},(_,i)=>i), ind=sets.filter(independent);
  const maximize=family=>[...family].filter(m=>V.every(i=>bit(m,i)||!family.has(m|(1<<i)))).sort((a,b)=>a-b);
  const same=(a,b)=>a.length===b.length&&a.every((x,i)=>x===b[i]);
  const bip=new Set(), tri=new Set();
  for(const i of ind)for(const j of ind)bip.add(i|j);
  for(const b of bip)for(const i of ind)tri.add(b|i);
  const bm=maximize(bip),tm=maximize(tri);
  const groups=[1,2,4,5,6,7,8,9,10].map(i=>1<<i).concat([9,6144]);
  const rowsAsMatrix=rows.map(m=>V.map(i=>bit(m,i)));
  requireFact(rows.length===13&&same(data.rows,rows)&&ind.length===177,'input matrix');
  requireFact(rows.every((m,i)=>!bit(m,i)&&independent(m)&&V.every(j=>bit(m,j)===bit(rows[j],i))),'triangle-free symmetric loopless');
  requireFact(q.every(Number.isSafeInteger)&&q.every(x=>x>0)&&sum(q)===35,'positive center');
  for(const i of V) {
    requireFact(dot(rowsAsMatrix[i],q)===12,'regular weighting');
    for(const j of V)requireFact(dot(rowsAsMatrix[i],inv.map(r=>r[j]))===(i===j?12:0),'inverse matrix');
  }
  const edges=V.flatMap(i=>V.filter(j=>j>i&&bit(rows[i],j)).map(j=>[i,j]));
  const stars=edges.map(([i,j])=>rows[i]|rows[j]).sort((a,b)=>a-b);
  const active=bm.filter(s=>mass(q,s)===24);
  requireFact(edges.length===28&&bip.size===4831&&bm.length===68&&same(stars,active),'bipartite support count or active sets');
  requireFact(Math.max(...bm.filter(s=>!stars.includes(s)).map(s=>mass(q,s)))===22,'next bipartite weight');
  for(const v of V)requireFact(sum(edges.filter(([i,j])=>bit(rows[i]|rows[j],v)).map(([i,j])=>q[i]*q[j]))===144,'fractional cover');
  requireFact(tri.size===8183&&same(tm,groups.map(m=>all^m).sort((a,b)=>a-b)),'three-colorable maximal supports');
  const rays=V.map(i=>({positive:1<<i,negative:0}));
  for(const m of ind)if(m)rays.push({positive:neigh(m),negative:m});
  let equality=[],maximum=[0,1];
  for(const r of rays){
    const g=V.map(i=>bit(r.positive,i)-bit(r.negative,i)),a=dot(q,g);
    requireFact((r.positive&r.negative)===0&&a>0&&edges.every(([i,j])=>g[i]+g[j]>=0),'edge cone');
    const numerator=inv.map(row=>dot(row,g.map(x=>a-35*x))),denominator=24*a;
    const norm=sum(numerator.map(Math.abs));
    if(norm*maximum[1]>maximum[0]*denominator){maximum=[norm,denominator];equality=[]}
    if(norm*maximum[1]===maximum[0]*denominator)equality.push(r);
  }
  requireFact(rays.length===189&&maximum[0]===104*maximum[1]&&same(equality.map(r=>r.positive),[1,8,2048,4096])&&equality.every(r=>!r.negative),'sharp norm certificate');
  const endpoint=[0,105,70,70,105,105,140,105,105,140,105,35,35];
  requireFact(sum(endpoint)===1120&&Math.max(...bm.map(m=>mass(endpoint,m)))===770,'sharp boundary point');
  const l1=sum(q.map((v,i)=>Math.abs(32*v-endpoint[i])));
  requireFact(l1===208&&770-24*32===2&&l1===104*(770-24*32),'sharp coefficient at endpoint');
  const counts=bm.reduce((c,m)=>{const k=verts(m).length;c[k]=(c[k]||0)+1;return c},{});
  return {guardSha256:data.source_sha256,independent:ind.length,bipartite:bip.size,maximalBipartite:bm.length,maximalBipartiteBySize:counts,
    activeEdgeUnions:active.length,nextRegularMassNumerator:22,positiveConeGenerators:rays.length,sharpBipartiteL1Divisor:104,
    maximizingPositiveCoordinates:equality.map(r=>Math.log2(r.positive)),threeColorable:tri.size,maximalThreeColorable:tm.length,deletionGroups:groups.map(verts)};
}

const text = name => readFileSync(new URL(name, import.meta.url), 'utf8');
const guard = text('../c00-sharpness/C00PrimitiveGuard.lean');
const data = JSON.parse(text('../vega-uniform/regular-center/regular-center.json'));
const digest = createHash('sha256').update(guard).digest('hex');
if (digest !== data.source_sha256 || digest !== '680f3e5fcf2698f80a6c54912f2a59456f084c0c6ee78410326302b82b34324b') throw Error('Original graph digest changed');
console.log(JSON.stringify(verifyProfile(guard, data), null, 2));
