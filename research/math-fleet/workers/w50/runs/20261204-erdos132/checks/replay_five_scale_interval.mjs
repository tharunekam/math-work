// Exact coefficient comparisons in Z[t]. The vertical unit is H=2*height
// with H^2=-t^2+6t-1. The (a,b,c) row is the site ((a+b*t)/2,c*H/2).
const sites = [[0,0,0],[-2,0,0],[2,0,0],[1,-1,1],[-1,1,-1]];
const base = [[0,1,1,0,0],[1,0,4,2,0],[1,4,0,0,2],[0,2,0,0,0],[0,0,2,0,0]];
const coefficient = [[0,0,0,1,1],[0,0,0,0,2],[0,0,0,2,0],[1,0,2,0,4],[1,2,0,4,0]];
let entries=0;
for (const [i,u] of sites.entries()) {
  for (const [j,v] of sites.entries()) {
    const [a,b,c] = u.map((t,l) => t-v[l]);
    const squared4 = [a*a-c*c,2*a*b+6*c*c,b*b-c*c];
    const target = [4*base[i][j],4*coefficient[i][j],0];
    if (squared4.some((v,k)=>v!==target[k])) throw Error('coefficient mismatch at '+[i,j]);
    if (i!==j && (base[i][j]>0)===(coefficient[i][j]>0)) throw Error('mixed/zero entry at '+[i,j]);
    entries++;
  }
}
const certificate = {status:'passed',ordered_entries:entries,unordered_distinct_edges:10,
    four_height_squared_coefficients:[-1,6,-1],upper_square_bound_about_3:8,
    explanation:'All squared distances are exactly base+t*coefficient, and all ten different-site entries are positive when t>0. The 0,1,3 Heron determinant is the same -t^2+6t-1.'};
console.log(JSON.stringify(certificate,null,2));
