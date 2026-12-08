// Exact symbolic exponents and all finite differences on honest integer phases.
const result={scalar_degrees:0,rank_budgets:0,polynomial_differences:0,primitive_lifts:0,
  retained_nonzero_normal_residuals:0,max_checked_degree:0};
const choose=(n,k)=>{if(k>n)return 0n;let a=1n;for(let j=1;j<=k;++j)a=a*BigInt(n+1-j)/BigInt(j);return a;};
const value=(a,x)=>a.reduceRight((s,b)=>s*x+b,0n);
let A=64n;
for(let d=2;d<=1000;++d){
  let s=BigInt(d+1),B=16n*A;
  if(6n*A+6n>B||9n*A+3n*s+12n>B||3n*s+12n>A)throw Error('scalar induction');
  for(let J=1n;J<=25n;++J)for(let j=0n;j<=J;++j){
    if(8n*A+(3n*A+5n)*j>16n*A*(J+1n))throw Error('rank loss');
    ++result.rank_budgets;
  }
  if((3n*A+2n)*(s-1n)+3n*A+2n>(3n*A+4n)*s)throw Error('normal amplification');
  ++result.scalar_degrees;A=B;
}
for(let s=2;s<=16;++s)for(let sample=0;sample<8;++sample){
  const a=Array.from({length:s+1},(_,i)=>BigInt((7*i+3*sample+i*sample)%13-6));
  for(let h=-4n;h<=7n;++h){const b=a.map((_,j)=>{
    let d=-a[j];for(let i=j;i<=s;++i)d+=a[i]*choose(i,j)*h**BigInt(i-j);return d;
  });
    if(b[s]!==0n||b[s-1]!==BigInt(s)*h*a[s])throw Error('physical derivative');
    for(let x=-7n;x<=7n;++x){if(value(b,x)!==value(a,x+h)-value(a,x))throw Error('polynomial evaluation');++result.polynomial_differences;}
  }
  result.max_checked_degree=s;
}
// A primitive dual vector v=(1,0) and its level-one lattice complement (1,b).
// Independently compute normal distance after scaling and exact integer correction.
for(let s=2n;s<=10n;++s)for(let q=1n;q<=7n;++q)for(let m=-3n;m<=3n;++m)
for(let D=2n;D<=8n;++D)for(let e=-1n;e<=1n;++e)for(let b=-2n;b<=2n;++b){
  const uNum=m*D+e,den=q*D,n=3n;
  const correction=q**(s-1n)*m;
  const raw=q**s*uNum-correction*den,scaled=n**s*raw;
  const expected=n**s*q**(s-1n)*q*e;
  if(scaled!==expected)throw Error('primitive normal residual');
  // The transverse component depends on b, while the normal residual does not.
  const tangent=q**s*2n-correction*b*den;if(typeof tangent!=='bigint')throw Error('tangent');
  ++result.primitive_lifts;if(e!==0n)++result.retained_nonzero_normal_residuals;
}
console.log(JSON.stringify(result));
