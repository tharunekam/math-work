function gcd(a,b) {
  if(a<0n)a=-a;
  while(b){ const r=a%b; a=b; b=r; }
  return a;
}
function rational(a,b=1n) {
  if(b<=0n)throw Error('nonpositive denominator');
  const d=gcd(a,b); return [a/d,b/d];
}
const add=(x,y)=>rational(x[0]*y[1]+y[0]*x[1],x[1]*y[1]);
const sub=(x,y)=>rational(x[0]*y[1]-y[0]*x[1],x[1]*y[1]);
const mul=(x,y)=>rational(x[0]*y[0],x[1]*y[1]);
const div=(x,y)=>rational(x[0]*y[1],x[1]*y[0]);
const le=(x,y)=>x[0]*y[1]<=y[0]*x[1];
const pow=(x,n)=>[x[0]**n,x[1]**n];
function factors(g) {
  let p=[1n];
  for(let i=1;i<=g;i++){
    const next=[...p,0n];
    for(let j=1;j<next.length;j++)next[j]+=BigInt(i)*p[j-1];
    p=next;
  }
  return p;
}
function polyMultiply(a,b,limit) {
  const out=Array.from({length:Math.min(limit+1,a.length+b.length-1)},()=>[0n,1n]);
  for(let i=0;i<a.length;i++)for(let j=0;j<b.length&&i+j<out.length;j++)
    out[i+j]=add(out[i+j],mul(a[i],b[j]));
  return out;
}
function truncatedPower(a,b,limit) {
  let out=[[1n,1n]];
  for(let i=0;i<b;i++)out=polyMultiply(out,a,limit);
  return out;
}
function polynomialPart(g,b) {
  const k=g/b,F=factors(g),Q=[[1n,1n]];
  for(let j=1;j<=k;j++){
    const partial=truncatedPower(Q,b,j)[j]||[0n,1n];
    Q.push(div(sub(rational(F[j]),partial),rational(BigInt(b))));
  }
  const check=truncatedPower(Q,b,k);
  for(let i=0;i<=k;i++)if(check[i][0]!==F[i]||check[i][1]!==1n)throw Error('polynomial mismatch');
  return Q;
}
function valuation(n) {
  if(n===0n)throw Error('zero valuation');
  return (n&-n).toString(2).length-1;
}
function factorialVal(n) {
  let v=0; for(let i=1;i<=n;i++)v+=valuation(BigInt(i)); return v;
}
function model(d,exponents) {
  let e=[1n],lead=1n,r=[0n,1n];
  for(const i of exponents){
    const w=1n<<BigInt(i);
    r=add(r,rational(1n,w)); lead*=w*BigInt(d+e.length-1); e.push(0n);
    for(let k=e.length-1;k>=1;k--)e[k]+=w*e[k-1];
  }
  let m=e.at(-1);
  for(let k=e.length-2;k>=0;k--)m=e[k]+BigInt(d+k)*m;
  return {A:rational(m,lead),r};
}
function verify(){
  let rationalProfiles=0,squarePairs=0,polynomialComparisons=0,denominatorValues=0;
  for(const gap of [2,4,6,8,10,12,16,20,24,32]){
    for(let b=2;b<=gap;b++)if(gap%b===0){
      const Q=polynomialPart(gap,b),k=gap/b;
      if(k>=2){
        const shift=rational(BigInt(gap+1),2n);
        const next=sub(Q[2],mul(rational(BigInt(k*(k-1))/2n),pow(shift,2n)));
        const expected=rational(-BigInt(gap*(gap*gap-1)),24n*BigInt(b));
        if(next[0]!==expected[0]||next[1]!==expected[1])throw Error('distinct root coefficient');
      }
      polynomialComparisons++;
    }
    for(const p0 of [gap+1,gap+9,gap+17]){
      const p=BigInt(p0),g=BigInt(gap),mu=rational(2n*p+g+1n,2n);
      let P=1n; for(let i=1n;i<=g;i++)P*=p+i;
      const amError=rational(g*g-1n,12n*p),PI=rational(P);
      if(!le(pow(sub(mu,amError),g),PI)||!le(PI,pow(mu,g)))throw Error('AM-HM');
      for(const d of [1,3])for(const salt of [1,2,3]){
        const e=4-d;
        const shape=(size,side)=>Array.from({length:size},(_,i)=>i===0?1:1+5*i+(side?0:(i+salt)%3));
        const A=model(d,shape(p0-d+1,true)),B=model(e,shape(p0+gap-e+1,false));
        const D=sub(A.r,B.r),center=sub(mu,div(D,rational(g)));
        const K=div(mul(PI,B.A),A.A),err=rational(g*g+108n,12n*p);
        if(!le(pow(sub(center,err),g),K)||!le(K,pow(add(center,err),g)))throw Error('root enclosure');
        rationalProfiles++;
      }
    }
  }
  for(let k=1;k<=32;k++){
    if(k%4===0)continue;
    const Q=polynomialPart(2*k,2),expected=k%2?-k-factorialVal(k):-factorialVal(k/2);
    for(let x=-9;x<=19;x++){
      let v=[0n,1n];
      for(const c of Q)v=add(mul(v,rational(BigInt(x))),c);
      if(valuation(v[0])-valuation(v[1])!==expected)throw Error('dyadic denominator');
      denominatorValues++;
    }
  }
  for(let p=7n;p<=500n;p+=2n){
    const Y=p*p+5n*p+5n,P=(p+1n)*(p+2n)*(p+3n)*(p+4n);
    if(Y*Y-1n!==P||Y%2n!==1n)throw Error('square completion');
    for(let j=2n;j<=44n;j+=2n){
      const K=1n<<j,delta=P>K?P-K:K-P,mx=P>K?P:K;
      if(delta*(Y+1n)<2n*mx)throw Error('even squares');
      squarePairs++;
    }
  }
  return {exact_normalized_profiles:rationalProfiles,root_polynomial_checks:polynomialComparisons,
    valuation_evaluations:denominatorValues,exact_quartic_square_comparisons:squarePairs};
}
if(typeof module!=='undefined'&&require.main===module)process.stdout.write(JSON.stringify(verify(),null,2)+'\n');
