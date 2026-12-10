# All-rank exact streaming priority-polynomial integration

W67 disjoint repeated-fibre lower strand; root IN_PROGRESS. A mesh-free exact arithmetic alternative to full Bernstein convolution for fixed count terms. This is an elementary logarithmic-derivative coefficient recurrence, not a claim of novelty about polynomial arithmetic. It is not yet used for the large-q density bound.

Fix any conditional summand in the selected/absent-child excess-class formula. At fixed occupancy and rational selection probabilities every nonblocking class probability is a product of affine priority factors (including constants); each blocking probability is its complement. With w=1-t, the summand is therefore a nonnegative scalar times a finite product of rational polynomials F_i(w) with nonnegative integer multiplicities m_i. This also includes singleton tails and all higher ranks, without needing the gap-two factor structure.

Clear denominators F_i=P_i/d_i, d_i>0, and discard exponent-zero factors. An identically zero factor of positive multiplicity makes the summand zero. Otherwise strip the maximal w-power from P_i, writing P_i=w^v_i A_i with A_i(0) nonzero. Constants can be folded into the leading coefficient. Collect identical nonconstant A_i, adding their multiplicities. Put
    z=sum_i m_i v_i, den=prod_i d_i^m_i,
    C(w)=prod_i A_i(w)^m_i=sum_{n=0}^M c_n w^n,
    D(w)=prod_{i distinct nonconstant} A_i(w)=sum_{j=0}^d D_j w^j,
    N(w)=sum_i m_i A_i'(w) prod_{l!=i} A_l(w)=sum_j N_j w^j.
Here C(0)=prod_i A_i(0)^m_i, D_0!=0, M=sum_i m_i deg A_i. By the product rule D C'=N C as an identity of integer polynomials. Taking the coefficient of w^n gives
    D_0 (n+1)c_{n+1}
      = sum_{j=0}^{min(n,deg N)} N_j c_{n-j}
        - sum_{j=1}^{min(n,d)} D_j (n-j+1)c_{n-j+1}.
All divisions are exact because the coefficients of C are integers. The zero-degree case is trivial. D,N can be accumulated simultaneously by (D,N)->(DA,NA+mDA'), with D on the right the old D. No inverse or formal infinite series is required.

Since deg N<=d-1, the recurrence stores at most d+1 recent coefficients; repeated multiplicities increase M but not d. After setup, O(Md) arithmetic operations suffice, with O(d) coefficient slots plus exact accumulators and the input. This is an arithmetic-operation count, not a bit-complexity claim; coefficients and denominators can become large. It can be slower than positive capped integration when M is enormous, and signed cancellation forbids naive directed fixed-point recurrence. Exact integer arithmetic is essential.

For nonnegative integers a,b the exact beta-weighted integral is
    integral_0^1 w^a(1-w)^b prod_i F_i(w)^m_i dw
      = (1/den) sum_{n=0}^M c_n * b! / prod_{j=1}^{b+1}(z+n+a+j).
Accumulate each term as it is generated; there is no need to store the degree-M polynomial. The unweighted case is a=b=0. Because each physical conditional term has nonnegative probability, summing these exact integrals with nonnegative count multiplicities gives the exact construction probability, a lower certificate after the existing alteration/retention comparison. This does not give an extremal upper bound or density equality. If only capped coefficient prefixes are needed, stop the recurrence early; raw moments can likewise be computed using a shifted polynomial at w=1 (with its own stripped zero factors). For zero endpoints the w-shift is exact, and roots at w=1 need no special division.

## Executed exact regression

Independent full integer convolution verifies coefficients and beta integrals. The physical checks use all Boolean singleton and loop/pair events at five rational priorities for q=2,3. The primitive endpoint pairs have denominator two, include constants and zeros, and are combined into blocking complements. Regression intentionally includes repeated factors, signed coefficients, zero and shifted products, and zero exponents. The recurrence is generic, not restricted to this small test. This is not Lean kernel verification.

```js
function replay(){
  const sum=a=>a.reduce((x,y)=>x+y,0n), gcd=(x,y)=>{x=x<0n?-x:x;y=y<0n?-y:y;while(y)[x,y]=[y,x%y];return x;}, rat=(x,y)=>{if(!y)throw Error("zero denominator");if(y<0n){x=-x;y=-y;}let g=gcd(x,y);return [x/g,y/g]}, add=(a,b)=>rat(a[0]*b[1]+b[0]*a[1],a[1]*b[1]), mulr=(a,b)=>rat(a[0]*b[0],a[1]*b[1]), eq=(a,b)=>a[0]*b[1]===b[0]*a[1];
  const trim=a=>{a=a.slice();while(a.length>1&&!a.at(-1))a.pop();return a}, mul=(a,b)=>{let c=Array(a.length+b.length-1).fill(0n);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]+=a[i]*b[j];return trim(c)}, plus=(a,b)=>trim(Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]||0n)+(b[i]||0n))), deriv=a=>a.length===1?[0n]:a.slice(1).map((v,i)=>BigInt(i+1)*v), scale=(a,s)=>a.map(v=>v*s);
  const evalp=(a,w)=>a.reduceRight((v,c)=>add(mulr(v,w),[c,1n]),[0n,1n]);
  const beta=(n,b)=>{let d=1n,num=1n;for(let j=1;j<=b+1;j++){d*=BigInt(n+j);if(j<=b)num*=BigInt(j);}return rat(num,d)};
  function full(factors){let a=[1n],den=1n;for(let {p,d,m} of factors){for(let j=0;j<m;j++)a=mul(a,p);den*=d**BigInt(m)}return {a,den}}
  function stream(factors,weights,visit=()=>{}){
    let shift=0,degree=0,den=1n,c0=1n;const distinct=new Map();
    for(let {p,d,m} of factors){if(!m)continue;if(d<=0n||m<0||!Number.isInteger(m))throw Error("input");p=trim(p);den*=d**BigInt(m);if(p.length===1&&p[0]===0n)return {zero:true,degree:0,shift:0,order:0,values:weights.map(()=>[0n,1n]),steps:0};let k=0;while(!p[k])k++;shift+=m*k;p=p.slice(k);c0*=p[0]**BigInt(m);degree+=m*(p.length-1);if(p.length===1)continue;let key=p.join(",");let v=distinct.get(key);if(v)v.m+=m;else distinct.set(key,{p,m});}
    let D=[1n],N=[0n];for(let {p,m} of distinct.values()){N=plus(mul(N,p),scale(mul(D,deriv(p)),BigInt(m)));D=mul(D,p)}
    let order=D.length-1,ring=Array(order+1).fill(0n),values=weights.map(()=>[0n,1n]);ring[0]=c0;const get=k=>ring[k%(order+1)];
    function credit(n,c){visit(shift+n,c,den);for(let j=0;j<weights.length;j++){let [a,b]=weights[j];values[j]=add(values[j],mulr([c,den],beta(shift+n+a,b)))}}
    credit(0,c0);
    for(let n=0;n<degree;n++){
      let rhs=0n;for(let j=0;j<N.length&&j<=n;j++)rhs+=N[j]*get(n-j);for(let j=1;j<D.length&&j<=n;j++)rhs-=D[j]*BigInt(n-j+1)*get(n-j+1);
      const divisor=D[0]*BigInt(n+1);if(rhs%divisor)throw Error("nonintegral recurrence");const c=rhs/divisor;ring[(n+1)%(order+1)]=c;credit(n+1,c);
    }
    return {zero:false,degree,shift,order,values,steps:degree};
  }
  const weights=[[0,0],[1,2],[3,1]],opts=[];for(let a=0n;a<=2n;a++)for(let b=0n;b<=a;b++)opts.push([b,a-b]);let roster=[];function build(f,n){if(!n){let G=f.reduce(mul,[1n]),d=2n**BigInt(f.length),H=plus([d],scale(G,-1n));roster.push({p:G,d},{p:H,d});return;}for(let p of opts)build([...f,p],n-1)}for(let n=1;n<=3;n++)build([],n);
  let cases=0,coefficientChecks=0,integralChecks=0,zeroCases=0,shiftCases=0,reducedCases=0,steps=0,maxDegree=0,maxOrder=0;
  function check(factors){let z=full(factors),seen=Array(z.a.length).fill(false);let v=stream(factors,weights,(i,c,d)=>{if(!eq([c,d],[z.a[i]||0n,z.den]))throw Error("coefficient");if(i<z.a.length)seen[i]=true;coefficientChecks++});for(let i=0;i<z.a.length;i++)if(!seen[i]&&z.a[i]!==0n)throw Error("omitted coefficient");for(let j=0;j<weights.length;j++){let [a,b]=weights[j];let x=z.a.reduce((s,c,n)=>add(s,mulr([c,z.den],beta(n+a,b))),[0n,1n]);if(!eq(v.values[j],x)||x[0]<0n)throw Error("weighted integral");integralChecks++}cases++;if(v.zero)zeroCases++;if(v.shift)shiftCases++;if(v.degree>v.order)reducedCases++;steps+=v.steps;maxDegree=Math.max(maxDegree,v.degree+v.shift);maxOrder=Math.max(maxOrder,v.order);return v}
  for(let i=0;i<roster.length;i++)for(let m=0;m<=5;m++)check([{...roster[i],m}]);
  for(let i=0;i<7000;i++){const ix=[i%roster.length,(i*37+11)%roster.length,(i*113+97)%roster.length];check(ix.map((x,j)=>({...roster[x],m:((i>>(2*j))+j)%4})))}
  // Exact q<=3 physical selected-singleton and loop/pair blocker experiments.
  let physicalCases=0,physicalChecks=0,maskIntegrals=0;
  for(let q=2;q<=3;q++)for(let seed=0;seed<60;seed++){
    const E=[];for(let i=0;i<q;i++)for(let j=0;j<=i;j++)E.push([i,j]);
    const gs=Array.from({length:q+E.length},(_,i)=>{let p=opts[(seed*13+i*17+(seed>>2)*i)%opts.length];return {p,d:2n}}),comp=x=>({p:plus([x.d],scale(x.p,-1n)),d:x.d});
    let total=[0n,1n],terms=[];
    for(let mask=0;mask<2**q;mask++){const fs=[];for(let i=0;i<q;i++)fs.push({...((mask>>i&1)?gs[i]:comp(gs[i])),m:1});for(let e=0;e<E.length;e++){let [i,j]=E[e];if((mask>>i&1)&&(mask>>j&1))fs.push({...comp(gs[q+e]),m:1})}let v=check(fs);total=add(total,v.values[0]);terms.push(full(fs));maskIntegrals++}
    if(total[0]<0n||total[0]>total[1])throw Error("probability integral");
    for(let w of [[0n,1n],[1n,4n],[1n,2n],[3n,4n],[1n,1n]]){let ps=gs.map(x=>mulr(evalp(x.p,w),[1n,x.d])),brute=[0n,1n];for(let mask=0;mask<2**gs.length;mask++){if(E.some(([i,j],e)=>(mask>>i&1)&&(mask>>j&1)&&(mask>>(q+e)&1)))continue;let v=[1n,1n];for(let i=0;i<ps.length;i++){let p=ps[i];v=mulr(v,mask>>i&1?p:[p[1]-p[0],p[1]])}brute=add(brute,v)}let direct=terms.reduce((s,x)=>add(s,mulr(evalp(x.a,w),[1n,x.den])),[0n,1n]);if(!eq(brute,direct))throw Error("physical");physicalChecks++}physicalCases++;
  }
  return {primitivePolynomials:roster.length,cases,coefficientChecks,integralChecks,zeroCases,shiftCases,reducedCases,steps,maxDegree,maxOrder,physicalCases,physicalChecks,maskIntegrals};
}
console.log(JSON.stringify(replay(),null,2));
```

```json
{
  "primitivePolynomials": 516,
  "cases": 10816,
  "coefficientChecks": 29423,
  "integralChecks": 32448,
  "zeroCases": 3328,
  "shiftCases": 2934,
  "reducedCases": 3534,
  "steps": 21935,
  "maxDegree": 21,
  "maxOrder": 6,
  "physicalCases": 120,
  "physicalChecks": 600,
  "maskIntegrals": 720
}
```
