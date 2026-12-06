'use strict';

// Compute all cubic coefficients of T(bar T(w,w), A w) for a real integral cubic.
// Monomials repeated in a third derivative contribute with their full multiplicity.
function check(name, n, monomials) {
  const p=1009, range=Array.from({length:n},(_,i)=>i);
  const tensor=range.map(()=>range.map(()=>Array(n).fill(0)));
  for(const [i,j,k,value] of monomials){
    for(const [a,b,c] of [[i,j,k],[i,k,j],[j,i,k],[j,k,i],[k,i,j],[k,j,i]])
      tensor[a][b][c]+=value;
  }
  const mod=x=>(x%p+p)%p, pivots=new Map();
  for(const a of range) for(const i of range) for(let j=i;j<n;++j) for(let k=j;k<n;++k){
    const row=Array(n*n).fill(0);
    // Symmetrization with all six permutations scales each coefficient by
    // a nonzero integer depending only on its monomial multiplicities.
    for(const [u,v,w] of [[i,j,k],[i,k,j],[j,i,k],[j,k,i],[k,i,j],[k,j,i]])
      for(const b of range) for(const h of range)
        row[b*n+w]+=tensor[a][b][h]*tensor[h][u][v];
    for(let l=0;l<row.length;++l){
      const lead=mod(row[l]);
      if(!lead) continue;
      const pivot=pivots.get(l);
      if(pivot) for(let t=l;t<row.length;++t) row[t]=mod(row[t]-lead*pivot[t]);
      else {
        let inverse=1; while(mod(inverse*lead)!==1) ++inverse;
        for(let t=l;t<row.length;++t) row[t]=mod(row[t]*inverse);
        pivots.set(l,row); break;
      }
    }
  }
  return {name,dimension:n,prime:p,rank:pivots.size,columns:n*n};
}

function verify(){
  const binary=[[0,3,3,1],[1,3,4,2],[2,4,4,1]];
  const one=[[5,5,3,1],[5,3,4,3],[3,3,3,2]];
  const two=[[6,6,4,2],[5,6,3,3],[6,4,4,1]];
  const ternary=[[0,4,4,1],[1,5,5,2],[2,6,6,3],[3,4,5,1],[4,5,6,4]];
  const rows=[
    check('binary pencil with one spectator',6,[...binary,...one]),
    check('binary pencil with two spectators',7,[...binary,...one,...two]),
    check('four independent ternary quadrics',7,ternary),
    check('cone negative control',7,[...binary,...one,[6,3,3,1]])
  ];
  for(const row of rows.slice(0,3)) if(row.rank!==row.columns) throw Error(row.name);
  if(rows[3].rank>=rows[3].columns) throw Error('Cone control failed');
  return rows;
}
module.exports={verify};
if(require.main===module) console.log(JSON.stringify(verify(),null,2));
