// Exact 2x2 checks: entries are Gaussian integer numerators at denominator 2.
function add(a,b){return [a[0]+b[0],a[1]+b[1]]}
function mul(a,b){return [a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]]}
function star(a){return [a[0],-a[1]]}
function eq(a,b){return a[0]===b[0]&&a[1]===b[1]}
function times(t,a){return [t*a[0],t*a[1]]}
const V=[[0,0],[2,0],[-2,0],[0,2],[0,-2],[1,0],[-1,0],[0,1],[0,-1],[1,1],[1,-1],[-1,1],[-1,-1]];
let screened=0,traced=0,projectors=0,zeroColumn=0,members=0;
for(const a of V)for(const b of V)for(const c of V)for(const d of V){
  screened++; const A=[[a,b],[c,d]];
  if(!eq(add(a,d),[2,0]))continue;traced++;
  let hermitian=eq(a,star(a))&&eq(d,star(d))&&eq(c,star(b));
  let idempotent=true,column=true;
  for(let i=0;i<2;i++)for(let l=0;l<2;l++){
    if(!eq(add(mul(A[i][0],A[0][l]),mul(A[i][1],A[1][l])),times(2,A[i][l])))idempotent=false;
    for(let j=0;j<2;j++){
      const norm=add(mul(A[0][j],star(A[0][j])),mul(A[1][j],star(A[1][j])));
      const lhs=mul(A[i][l],norm),rhs=times(2,mul(A[i][j],star(A[l][j]))); if(!eq(lhs,rhs))column=false;
    }
  }
  if(column!==(hermitian&&idempotent))throw Error("projector disagreement");
  if(!column)continue;projectors++;
  const cols=[[a,c],[b,d]];
  if(cols.some(v=>v.every(w=>eq(w,[0,0]))))zeroColumn++;
  const f=v=>add(mul(v[0],v[0]),mul(v[1],v[1]));
  const pivot=cols.find(v=>v.some(w=>!eq(w,[0,0])));
  const inSet=eq(f(pivot),[0,0]);
  if(inSet!==cols.every(v=>eq(f(v),[0,0])))throw Error("column equation disagreement");
  if(inSet)members++;
}
console.log(JSON.stringify({ambient_matrices:screened,trace_one:traced,projectors,zero_column_projectors:zeroColumn,projectors_in_quadratic_locus:members,mismatches:0}));
