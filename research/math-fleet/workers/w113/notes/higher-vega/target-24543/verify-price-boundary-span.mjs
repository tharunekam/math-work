import assert from 'node:assert/strict';

// Fraction-free elimination with row exchanges. The pivot at the last step is the
// signed determinant of an integral square matrix, up to the accumulated swaps.
function determinant(rows){
 const a=rows.map(v=>v.map(BigInt)),n=a.length;assert.ok(n&&a.every(v=>v.length===n));
 let old=1n,sign=1n;
 for(let i=0;i<n-1;i++){
  let k=i;while(k<n&&a[k][i]===0n)k++;
  if(k===n)return 0n;
  if(k!==i){[a[k],a[i]]=[a[i],a[k]];sign=-sign;}
  const pivot=a[i][i];
  for(let r=i+1;r<n;r++)for(let c=i+1;c<n;c++){
   const b=a[r][c]*pivot-a[r][i]*a[i][c];assert.equal(b%old,0n);a[r][c]=b/old;
  }
  old=pivot;
 }
 return sign*a[n-1][n-1];
}
export function verifyBoundarySpan(contact,row){
 const V=contact.vertices,n=V[0].length,N=row.homogeneous_normals,r=row.affine_dimension+1;
 assert.equal(V.length,row.corners);assert.equal(r+N.length,n);
 assert.equal(row.basis_rows.length,r);assert.equal(row.basis_columns.length,r);
 assert.ok(V.every(v=>v.length===n&&v.every(x=>Number.isSafeInteger(x)&&x>=0)&&v.some(x=>x>0)));
 assert.ok(N.every(u=>u.length===n&&u.every(Number.isSafeInteger)));
 for(const v of V)for(const a of N)assert.equal(v.reduce((s,x,i)=>s+BigInt(x)*BigInt(a[i]),0n),0n);
 const minor=determinant(row.basis_rows.map(i=>row.basis_columns.map(j=>V[i][j])));
 assert.equal(minor.toString(),row.minor);assert.notEqual(minor,0n);
 const free=Array.from({length:n},(_,j)=>j).filter(j=>!row.basis_columns.includes(j));
 assert.notEqual(determinant(N.map(u=>free.map(j=>u[j]))),0n);
 return {corners:V.length,affine_dimension:r-1,minor:row.minor};
}
