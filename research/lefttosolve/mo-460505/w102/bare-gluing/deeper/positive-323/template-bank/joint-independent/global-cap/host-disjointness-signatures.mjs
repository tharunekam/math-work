// The ternary opposition matrix for three-dimensional host spaces and
// four-dimensional test spaces in F3^7. A four-space is supplied by its
// three independent normal forms. No specimen-specific input is used.
export function pluckerOppositionBasis() {
  const n=7,trips=[],pairs=[];
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let k=j+1;k<n;k++)trips.push([i,j,k]);
  for(let i=0;i<trips.length;i++)for(let j=i;j<trips.length;j++)pairs.push([i,j]);
  const bits=pairs.map((_,i)=>1n<<BigInt(i)),mod=a=>(a%3+3)%3;
  function minors(X) {
    const [a,b,c]=X;
    return trips.map(([i,j,k])=>mod(a[i]*(b[j]*c[k]-b[k]*c[j])-a[j]*(b[i]*c[k]-b[k]*c[i])+a[k]*(b[i]*c[j]-b[j]*c[i])));
  }
  function quadratic(p) {
    let a=0n,b=0n;
    for(let k=0;k<pairs.length;k++){const [i,j]=pairs[k],v=p[i]*p[j]%3;if(v===1)a|=bits[k];else if(v===2)b|=bits[k];}
    return [a,b];
  }
  function insert(basis,a,b) {
    for(let i=0;i<basis.length;i++){
      const k=bits[i],one=!!(a&k),two=!!(b&k);if(!one&&!two)continue;
      const R=basis[i];if(!R){basis[i]=one?[a,b]:[b,a];return true;}
      const [c,d]=one?[R[1],R[0]]:R,x=~(a|b),y=~(c|d);
      [a,b]=[(x&c)|(a&y)|(b&d),(x&d)|(b&y)|(a&c)];
    }
    return false;
  }
  const rowSpace=Array(pairs.length).fill(null),basis=[],plucker=[],initial=Array.from({length:3},(_,i)=>Array.from({length:n},(_,j)=>+(i===j)));
  function visit(X){const p=minors(X),[a,b]=quadratic(p);if(insert(rowSpace,a,b)){basis.push(X);plucker.push(p);}}
  visit(initial);
  for(let i=0;i<basis.length;i++){
    const M=basis[i],cycle=M.map(row=>[row[6],...row.slice(0,6)]),shear=M.map(row=>row.map((v,k)=>k===1?(v+row[0])%3:v));
    visit(cycle);visit(shear);
  }
  const dual=Array(basis.length).fill(null),selected=[];
  for(let i=0;i<plucker.length;i++){
    let bits1=0n;for(let j=0;j<plucker.length;j++){let s=0;for(let k=0;k<trips.length;k++)s+=plucker[i][k]*plucker[j][k];if(s%3)bits1|=bits[j];}
    if(insert(dual,bits1,0n))selected.push(i);
  }
  const code=r=>r.reduce((v,b,i)=>v+b*3**i,0);
  return {field:3,dimension:7,host_vector_dimension:3,test_vector_dimension:4,
    exterior_dimension:trips.length,symmetric_coordinates:pairs.length,quadratic_orbit_span_rank:basis.length,
    complement_matrix_rank:selected.length,radical_dimension:basis.length-selected.length,
    orbit_basis_coded:basis.map(M=>M.map(code)),test_normals_coded:selected.map(i=>basis[i].map(code)),test_basis_indices:selected};
}

// Independent verification using ordinary ternary elimination, without
// Plücker coordinates, orbit generation or bit-plane Gaussian arithmetic.
export function verifyOppositionMinor(coded) {
 const pow=Array.from({length:7},(_,i)=>3**i),trits=x=>pow.map(p=>Math.floor(x/p)%3),trans=v=>v.reduce((s,x,i)=>s+x*pow[i],0),mod=x=>(x%3+3)%3;
 const cache=Array.from({length:2187},(_,i)=>trits(i)),neg=x=>trans(cache[x].map(v=>(3-v)%3));
 const rep=x=>Math.min(x,neg(x)),models=coded.map(r=>r.map(x=>cache[x])),dot=(x,y)=>x.reduce((s,v,i)=>s+v*y[i],0)%3;
 const det=r=>mod(r[0][0]*(r[1][1]*r[2][2]-r[1][2]*r[2][1])-r[0][1]*(r[1][0]*r[2][2]-r[1][2]*r[2][0])+r[0][2]*(r[1][0]*r[2][1]-r[1][1]*r[2][0]));
 const mons=cache.filter(v=>v.reduce((a,b)=>a+b,0)===6);
 const xToM=new Map;function evaluations(p){
   if(!xToM.has(p))xToM.set(p,mons.map(m=>m.reduce((s,d,i)=>s*(d===0?1:d===1?cache[p][i]:cache[p][i]*cache[p][i])%3,1)));
   return xToM.get(p);
 }
 function axes(H) {const out=new Set;
   for(let i=1;i<27;i++){const c=cache[i],x=trans(pow.map((_,k)=>mod(c[0]*H[0][k]+c[1]*H[1][k]+c[2]*H[2][k])));if(!x)throw Error('dependent host basis');out.add(rep(x));}
   if(out.size!==13)throw Error('bad projective host size');return [...out];
 }
 function rank(A){let piv=0,d=1,ex=0;for(let c=0;c<A[0].length&&piv<A.length;c++){
  let j=piv;while(j<A.length&&!A[j][c])j++;if(j===A.length)continue;if(j!==piv){[A[piv],A[j]]=[A[j],A[piv]];d=3-d;ex++;}
  const lead=A[piv][c];d=d*lead%3;for(let k=c;k<A[piv].length;k++)A[piv][k]=A[piv][k]*lead%3;
  for(let i=piv+1;i<A.length;i++){const b=A[i][c];if(b)for(let k=c;k<A[i].length;k++)A[i][k]=(A[i][k]+(3-b)*A[piv][k])%3;}piv++;
 }return{rank:piv,determinant_mod_3:piv===A.length&&piv===A[0].length?d:0,swaps:ex};}
 const G=[],M=[],P=models.map(axes);let physicalChecks=0;
 for(let i=0;i<models.length;i++){
   const H=models[i],ps=P[i];G.push(new Uint8Array(models.length));
   for(let j=0;j<models.length;j++){const W=models[j],a=+(det(H.map(r=>W.map(w=>dot(r,w))))!==0);
    const b=ps.reduce((s,p)=>s+ +(W.every(w=>dot(w,cache[p])!==0)),0)%3;
    if(a!==b)throw Error('physical coset and algebraic complement differ');G[i][j]=a;physicalChecks++;
   }
   const sums=new Uint8Array(mons.length);for(const p of ps){const a=evaluations(p);for(let k=0;k<a.length;k++)sums[k]=(sums[k]+a[k])%3;}M.push(sums);
 }
 const gram=rank(G),moments=rank(M);
 if(models.length!==357||mons.length!==357||gram.rank!==357||moments.rank!==357)throw Error('full rank certificate failed');
 return {selected_hosts:models.length,selected_four_space_normals:models.length,total_degree_six_monomials:mons.length,distinct_host_axes_evaluated:xToM.size,physically_verified_incidence_entries:physicalChecks,opposition_minor:gram,moment_minor:moments};
}

import {readFileSync} from 'node:fs';
import {pathToFileURL} from 'node:url';
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
 const record=JSON.parse(readFileSync(process.argv[2],'utf8'));
 const output=pluckerOppositionBasis();
 if(JSON.stringify(output.test_normals_coded)!==JSON.stringify(record.test_normals_coded))throw Error('orbit basis differs');
 const certified=verifyOppositionMinor(record.test_normals_coded);
 if(JSON.stringify(certified)!==JSON.stringify(record.independent_physical_receipt))throw Error('independent geometric check differs');
 console.log(JSON.stringify({orbit_span:output.quadratic_orbit_span_rank,opposition_rank:output.complement_matrix_rank,...certified}));
}
