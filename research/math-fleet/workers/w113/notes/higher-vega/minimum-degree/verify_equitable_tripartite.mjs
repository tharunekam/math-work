// Exhaust all saturated equal tripartite graphs with two and three vertices per part.
// Enumerate the overlaps of an equitable three-coloring with a balanced five-cycle.
import assert from "node:assert/strict";

function integerOverlap() {
  const rows = [];
  for (let a=0; a<=3; a++) {
    for (let b=0; a+b<=3; b++) rows.push([a,b,3-a-b]);
  }
  let profiles=0, minimum=Infinity, attaining=0, sample;
  function visit(table, mass) {
    if (table.length === 5) {
      if (!mass.every(v => v === 5)) return;
      profiles++;
      const value=table.reduce((s,row,i) => s+row.reduce(
        (t,x,j) => t+x*table[(i+1)%5][j],0),0);
      if (value < minimum) { minimum=value; attaining=1; sample=table; }
      else if (value===minimum) attaining++;
      return;
    }
    for (const row of rows) {
      const next=mass.map((x,j) => x+row[j]);
      if (next.every(x => x<=5)) visit([...table,row], next);
    }
  }
  visit([], [0,0,0]);
  assert.equal(profiles,3391);
  assert.equal(minimum,1);
  assert.equal(attaining,30);
  return {profiles, minimum_unscaled:minimum, attaining, example:sample,
    minimum_probability_mass:"1/225"};
}

function graphCensus(n) {
  const counts={candidate_matrix_pairs:0, cross_saturated:0, degree_at_least_n:0,
    score_atoms:0, full_six_cycle_score_atoms:0, partial_score_atoms:0,
    strict_order_pairs:0};
  const mask=(1<<n)-1;
  const matrices=[];
  const bits=Array.from({length:1<<n},(_,x)=>x.toString(2).replaceAll("0","").length);
  for (let m=0; m<1<<(n*n); m++) {
    const rows=Array.from({length:n},(_,i)=>(m>>(n*i))&mask);
    const cols=Array.from({length:n},(_,i)=>rows.reduce((s,r,j)=>s|(((r>>i)&1)<<j),0));
    matrices.push({rows,cols});
  }
  function allowed(left,right) {
    let m=0;
    for(let i=0;i<n;i++) for(let j=0;j<n;j++)
      if (!(left.cols[i]&right.rows[j])) m |= 1<<(i*n+j);
    return m;
  }
  // The A->B and B->C matrices fix the entire C->A matrix of a
  // cross-saturated triangle-free tripartite graph.
  for(let p=0;p<matrices.length;p++) for(let q=0;q<matrices.length;q++) {
    counts.candidate_matrix_pairs++;
    const P=matrices[p], Q=matrices[q], R=matrices[allowed(Q,P)];
    if (allowed(R,Q)!==p || allowed(P,R)!==q) continue;
    counts.cross_saturated++;
    const pair=[P,Q,R];
    const scores=pair.map(m=>m.rows.map(r=>bits[r]));
    if (scores.some((a,i)=>a.some((s,j)=>s+bits[pair[(i+2)%3].cols[j]]<n))) continue;
    counts.degree_at_least_n++;
    for(let i=0;i<3;i++) for(let u=0;u<n;u++) for(let v=0;v<n;v++) {
      const x=scores[i][u], y=scores[(i+1)%3][v], edge=(pair[i].rows[u]>>v)&1;
      if (x!==y) { assert.equal(edge,Number(x>y)); counts.strict_order_pairs++; }
    }
    for(const t of new Set(scores.flat())) {
      counts.score_atoms++;
      const groups=scores.map(a=>[...a.keys()].filter(j=>a[j]===t));
      const level=groups.map((indices,i)=>indices.map(u=>groups[(i+1)%3].filter(
        v=>(pair[i].rows[u]>>v)&1)));
      const any=level.map(rows=>rows.some(r=>r.length));
      if (any.every(Boolean)) {
        counts.full_six_cycle_score_atoms++;
        for(let i=0;i<3;i++) {
          const j=(i+1)%3;
          assert(level[i].every(r=>2*r.length===groups[j].length));
          const distinct=new Set(level[i].map(r=>r.join(",")));
          assert.equal(distinct.size,2);
          for(const v of groups[j]) assert.equal(
            2*level[i].filter(r=>r.includes(v)).length,groups[i].length);
          const before=scores[i].filter(s=>s<t).length;
          assert.equal(2*before+groups[i].length,2*t);
        }
      } else {
        counts.partial_score_atoms++;
        for(let i=0;i<3;i++) if (any[i])
          assert(level[i].every(r=>r.length===groups[(i+1)%3].length));
      }
    }
  }
  return counts;
}

const finite=Object.fromEntries([2,3].map(n=>[n,graphCensus(n)]));
assert(finite[2].full_six_cycle_score_atoms>0);
console.log(JSON.stringify({equitable_five_cycle:integerOverlap(),
  cross_saturated_tripartite:finite},null,2));
