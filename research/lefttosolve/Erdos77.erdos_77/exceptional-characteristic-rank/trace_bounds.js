// Exact integer checks for the two entropy comparisons and modular trace geometry.
const entropy11 = 11n**22n < 2n**11n * 10n**20n;
const entropy5 = 2n**250n * 9n**27n * 16n**64n < 91n**91n;
if(!entropy11 || !entropy5) throw Error("entropy inequality failed");
let distanceCases=0, residueCases=0;
for(const p of [3,5,7,11,13,17,19,23,29,31]) {
  for(let h=1; h<=150; ++h) {
    const m=p*h+1;
    const ds=[];
    for(let d=2;d<=m;d+=2)
      if(d%p===0 || d%p===2) ds.push(d);
    if(ds.length!==h) throw Error("allowed distance count");
    ++distanceCases;
  }
  for(let j=1;j<=p-2;j++) {
    const res=(p-j)%p;
    if(res===0 || res===1) throw Error("bad half-distance residue");
    ++residueCases;
  }
}
console.log(JSON.stringify({real_distance_entropy:entropy11,localized_entropy:entropy5,
  exact_distance_cases:distanceCases,nonzero_progression_residues:residueCases,
  fixed_prime_number_theorem_moduli:[5,7],asymptotic_paper_result:"all characteristics p>=5",
  native_Lean_coverage:"separate finite principal-block theorem pending"}));

// Generate trace-fit equality examples over small prime fields. They illustrate the
// linear algebra; they are not claimed to have critical Ramsey order.
function popcount(x) {
  let n=0;
  while (x) { x &= x-1; n++; }
  return n;
}
function rankP(mat,p) {
  const a=mat.map(row=>row.slice());
  let r=0;
  for(let c=0;c<a[0].length && r<a.length;c++) {
    let v=r; while(v<a.length && a[v][c]===0)v++;
    if(v===a.length)continue;
    [a[r],a[v]]=[a[v],a[r]];
    let inv=1;while((inv*a[r][c])%p!==1)inv++;
    for(let j=c;j<a[r].length;j++)a[r][j]=a[r][j]*inv%p;
    for(let i=r+1;i<a.length;i++){
      const z=a[i][c];if(!z)continue;
      for(let j=c;j<a[i].length;j++)a[i][j]=(a[i][j]-z*a[r][j]%p+p)%p;
    }
    r++;
  }
  return r;
}
const examples=[];
for(const p of [2,3,5,7,11,13])for(let h=1;p*h+1<=15;h++){
  const m=p*h+1, all=(1<<m)-1;
  const pts=Array.from({length:m},(_,i)=>all^(1<<i));
  const seen=new Set(pts);
  for(let step=0;step<=all && pts.length<64;step++){
    const x=(step*1831+193)% (1<<m);
    if(seen.has(x)||popcount(x)%p!==0)continue;
    if(pts.every(y=>{const v=popcount(x&y)%p;return v===0||v===p-1;})){
      pts.push(x);seen.add(x);
    }
  }
  pts.push(pts[0]); // repeated false twin
  const A=pts.map(x=>pts.map(y=>(p-popcount(x&y)%p)%p));
  if(A.some((row,i)=>row[i]!==0||row.some(v=>v!==0&&v!==1)))throw Error("Boolean diagonal");
  const rank=rankP(A,p);if(rank!==m-1)throw Error("saturated trace rank");
  for(let i=0;i<A.length;i++)for(let j=0;j<A.length;j++){
    let d=0;for(let s=0;s<m;s++)d=(d+A[i][s]*A[s][j])%p;
    if((d+A[i][j])%p!==0)throw Error("reconstruction");
  }
  examples.push({p,m,vertices:pts.length,rank});
}
console.log(JSON.stringify({examples,finite_examples:examples.length}));
