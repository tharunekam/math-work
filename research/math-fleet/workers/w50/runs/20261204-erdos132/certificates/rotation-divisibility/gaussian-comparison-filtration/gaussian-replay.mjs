const delta = (u,v) => (u[0]-v[0])**2+(u[1]-v[1])**2;
function grid(n) {
  const m=2**n, zero=[0,0];
  const p=Array.from({length:m*m},(_,i)=>[Math.floor(i/m),i%m]);
  const norm=p.map(u=>delta(u,zero)%m);
  let models=0, deep=0;
  const common=Array(m).fill(0);
  for (let i=0;i<p.length;i++) for (let j=0;j<p.length;j++) {
    if(norm[i]!==norm[j] || delta(p[i],p[j])%m!==norm[i]) continue;
    ++models; ++common[norm[i]];
    if(norm[i]===0) ++deep;
  }
  if(models!==m*m || deep!==models || common.slice(1).some(Boolean)) throw new Error("noncontraction");
  return {precision:n,modulus:m,allAnchoredTriples:m**4,approximateModels:models,
          modelsInSingleGaussianClass:deep,nonzeroCommonSquaredLength:0};
}
const rows=Array.from({length:7},(_,i)=>grid(i));
const result={scope:"All triples (0,z,w) in ((Z/2^N)^2)^3 with all three squared distances congruent. Equalities are allowed to collapse any sites.",rows,
 total:rows.reduce((a,x)=>a+x.allAnchoredTriples,0)};
console.log(JSON.stringify(result,null,2));