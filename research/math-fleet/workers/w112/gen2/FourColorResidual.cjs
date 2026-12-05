'use strict';
// Enumerate labeled partitions of all residual endpoints of the color and ray differences.
// All order≤4 Laplace determinants are integers well within Number's exact range.
function analyze(t){
  const n=2*t+2, p=Array(n).fill(0), stats=[{},{}], failures=[0,0], examples=[null,null];
  function gcd(a,b){while(b){const z=a%b;a=b;b=z}return Math.abs(a)}
  function det(A){const k=A.length;if(!k)return 1;if(k===1)return A[0][0];let v=0;for(let j=0;j<k;j++){if(A[0][j])v+=(j%2?-1:1)*A[0][j]*det(A.slice(1).map(row=>row.filter((_,i)=>i!==j)))}return v}
  function combinations(m,k){let a=[];function rec(start,l){if(l.length===k){a.push(l);return}for(let i=start;i<=m-(k-l.length);i++)rec(i+1,[...l,i])}rec(0,[]);return a}
  const colsets=Array.from({length:t+1},(_,k)=>combinations(t,k));
  let parts=0;
  function visit(max){
    parts++;const rows=Array.from({length:max+1},()=>Array(t).fill(0));
    for(let j=0;j<t;j++){rows[p[0]][j]++;rows[p[1]][j]--;rows[p[2+2*j]][j]++;rows[p[3+2*j]][j]--}
    for(let separate=0;separate<=1;separate++){
      const M=separate?[...rows,Array(t).fill(1)]:rows;
      let rank=0,indices=[];
      for(let k=t;k>=1;k--){const R=combinations(M.length,k),g=[];for(const cols of colsets[k]){let d=0;for(const rs of R){d=gcd(d,det(rs.map(r=>cols.map(c=>M[r][c]))));if(d===1)break}g.push(d)}if(g.some(Boolean)){rank=k;indices=g;break}}
      const gAll=indices.reduce(gcd,0),ok=!rank||indices.includes(gAll);
      stats[separate][rank]=(stats[separate][rank]||0)+1;if(!ok){failures[separate]++;
        if(t===3){
          const edges=Array.from({length:t},(_,i)=>[p[2+2*i],p[3+2*i]]);
          const mids=Array.from(new Set(p)).filter(z=>z!==p[0]&&z!==p[1]);
          const has=(a,b)=>edges.some(([v,w])=>v===a&&w===b);
          if(separate||p[0]===p[1]||!has(p[0],p[1])||!mids.some(c=>has(p[0],c)&&has(c,p[1])))throw Error("Unexpected three-transition obstruction");
        }
        if(!examples[separate])examples[separate]={p:[...p],rank,indices,rows:M}}
    }
  }
  function assign(i,max){if(i===n){visit(max);return}for(let j=0;j<=max+1;j++){p[i]=j;assign(i+1,Math.max(max,j))}}
  assign(1,0);return {t,partitions:parts,rankHistogram:stats,failures,examples}
}

const expected = [{"partitions":2,"failures":[0,0]},{"partitions":15,"failures":[0,0]},{"partitions":203,"failures":[0,0]},{"partitions":4140,"failures":[6,0]},{"partitions":115975,"failures":[368,0]}];
const results=expected.map((e,t)=>{const r=analyze(t);if(r.partitions!==e.partitions||JSON.stringify(r.failures)!==JSON.stringify(e.failures))throw Error('Residual census mismatch at t='+t);return r});
console.log(JSON.stringify(results,null,2));
