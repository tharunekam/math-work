'use strict';
const {spectrum}=require('./natural-reflection-spectrum');
function per(A){const n=A.length,m=1<<n,d=Array(m).fill(0n);d[0]=1n;
 for(let k=1;k<m;k++){let r=-1;for(let t=k;t;t&=t-1)r++;
  for(let t=k;t;t&=t-1){const bit=t&-t,j=31-Math.clz32(bit);d[k]+=d[k^bit]*A[r][j];}}
 return d[m-1];}
function check(){
 let identities=0,natural=0,traceChecks=0,signedNegative=0;
 for(let n=2;n<=10;n++){const m=Math.floor(n/2),ind=Array.from({length:n},(_,i)=>i),sets=[];
  for(let mask=0;mask<1<<m;mask++){const tags=ind.slice(0,m).filter(i=>mask>>i&1),rest=ind.filter(i=>!tags.includes(i)&&!tags.includes(n-1-i));sets.push({tags,rest});}
  for(let seed=0;seed<5;seed++){
   const A=ind.map(i=>ind.map(j=>{if(seed===0)return BigInt(Math.abs(i-j));
     const a=Math.min(i*n+j,(n-1-i)*n+n-1-j);return BigInt(((a*13+3*seed)**2+a*seed)%17-(seed%2?8:0));}));
   const T=ind.map(i=>ind.map(j=>A[i][j]+A[i][n-1-j])),Q=ind.slice(0,m).map(i=>ind.slice(0,m).map(j=>A[i][j]-A[i][n-1-j]));
   const coeff=Array(2*m+1).fill(0n);let q2=0n;
   for(const I of sets)for(const J of sets)if(I.tags.length===J.tags.length){const k=I.tags.length;
     const B=I.rest.map(i=>J.rest.map(j=>T[i][j])),D=I.tags.flatMap(i=>[0,1].map(()=>J.tags.flatMap(j=>[Q[i][j],Q[i][j]])));
     const sector=per(D);if(sector<0n)signedNegative++;coeff[2*k]+=per(B)*sector;
     if(k===2)q2+=sector;
   }
   if(m>=2){
    const rows=Q.map(row=>row.reduce((a,z)=>a+z*z,0n)),cols=ind.slice(0,m).map(j=>Q.reduce((a,row)=>a+row[j]**2n,0n));
    const s=rows.reduce((a,x)=>a+x,0n),sites=Q.flat().reduce((a,x)=>a+x**4n,0n),rowcol=[...rows,...cols].reduce((a,x)=>a+x*x,0n);
    let trace=0n;for(let i=0;i<m;i++)for(let j=0;j<m;j++){let dot=0n;for(let k=0;k<m;k++)dot+=Q[i][k]*Q[j][k];trace+=dot*dot;}
    if(q2!==2n*s*s+4n*trace-6n*(rowcol-sites))throw Error('quartic invariant mismatch');traceChecks++;
   }
   for(const theta of [-2n,-1n,0n,1n,2n]){
     const direct=per(ind.map(i=>ind.map(j=>T[i][j]+theta*(2n*A[i][j]-T[i][j]))));
     const expanded=coeff.reduce((a,c,k)=>a+c*theta**BigInt(k),0n);
     if(expanded!==direct)throw Error('reflection expansion mismatch');identities++;
   }
   if(seed===0){const c=spectrum(n,n);
    for(let k=0;k<=n;k++){if(c[k]!==(coeff[k]||0n))throw Error('radial transfer mismatch');natural++;}}
  }
 }
 return {full_integer_polynomial_evaluations:identities,natural_radial_coefficient_checks:natural,quartic_trace_checks:traceChecks,negative_signed_submatrices_encountered:signedNegative};
}
module.exports={check};
if(require.main===module)console.log(JSON.stringify(check(),null,2));
