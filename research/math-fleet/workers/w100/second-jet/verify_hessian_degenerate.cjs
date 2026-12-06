'use strict';

const assert = require('node:assert/strict');
const prime = 1009;
function mod(n) { return (n % prime + prime) % prime; }
function rank(rows) {
  const pivots = new Map();
  for (const input of rows) {
    const row = input.map(mod);
    for (let j = 0; j < row.length; ++j) {
      if (!row[j]) continue;
      if (pivots.has(j)) {
        const lead = row[j], basis = pivots.get(j);
        for (let k=j; k<row.length; ++k) row[k]=mod(row[k]-lead*basis[k]);
      } else {
        let inv=1; while (mod(row[j]*inv)!==1) ++inv;
        for (let k=j; k<row.length; ++k) row[k]=mod(row[k]*inv);
        pivots.set(j,row);
        break;
      }
    }
  }
  return pivots.size;
}
function check(m) {
  const r=m*(m+1)/2, n=r+m, range=Array.from({length:n},(_,i)=>i);
  const matrices=range.map(()=>range.map(()=>Array(n).fill(0)));
  // Add a cubic monomial, retaining every derivative multiplicity.
  function monomial(i,j,k,coefficient) {
    for (const [a,b,c] of [[i,j,k],[i,k,j],[j,i,k],[j,k,i],[k,i,j],[k,j,i]])
      matrices[a][b][c]+=coefficient;
  }
  let mark=0;
  for (let i=0;i<m;++i) for (let j=i;j<m;++j) monomial(mark++,r+i,r+j,1);
  for (let i=0;i<m;++i) monomial(r+i,r+i,r+i,i+1);
  const dot=(x,y)=>mod(x.reduce((s,v,i)=>s+v*y[i],0));
  const hessian=x=>range.map(a=>range.map(b=>mod(range.reduce((s,i)=>s+x[i]*matrices[i][a][b],0))));
  const rows=[];
  let seed=19, maximumHessianRank=0;
  for (let point=0;point<4*n;++point) {
    const w=range.map(()=>{seed=(seed*48271)%2147483647;return seed%prime;});
    const M=hessian(w), twiceGradient=M.map(row=>dot(row,w)), H=hessian(twiceGradient);
    maximumHessianRank=Math.max(maximumHessianRank,rank(M));
    for(const row of H) rows.push(range.flatMap(a=>w.map(t=>mod(row[a]*t))));
  }
  function centroidRank(symmetric) {
    const pairs=range.flatMap(i=>range.filter(j=>symmetric?i<=j:i<j).map(j=>[i,j]));
    const rows=[];
    for(const M of matrices) for(let u=0;u<n;++u) for(let v=u+1;v<n;++v){
      rows.push(pairs.map(([i,j])=>{
        let entry=(v===j?M[u][i]:0)-(u===j?M[v][i]:0);
        if(i!==j) entry+=(symmetric?1:-1)*((v===i?M[u][j]:0)-(u===i?M[v][j]:0));
        return entry;
      }));
    }
    return {columns:pairs.length,rank:rank(rows)};
  }
  const result={base_dimension:m,complex_dimension:n,maximum_hessian_rank:maximumHessianRank,
    anti_linear_rank:rank(rows),anti_linear_columns:n*n,real_skew:centroidRank(false),
    real_symmetric:centroidRank(true),prime};
  assert.equal(result.maximum_hessian_rank,2*m);
  assert.equal(result.anti_linear_rank,n*n);
  assert.equal(result.real_skew.rank,result.real_skew.columns);
  assert.equal(result.real_symmetric.rank+1,result.real_symmetric.columns);
  return result;
}
module.exports={check};
if(require.main===module) console.log(JSON.stringify([2,3,4].map(check),null,2));
