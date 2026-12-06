/* Finite exact audit of variable area classes and the quantitative prime supply. */
const check=(x,m)=>{if(!x)throw Error(m);};
const C={coefficients:0,primeSteps:0,factorTargetsAboveLimit:0,largestFactored:0,
  largestPrime:0,areaTriangles:0,nondegenerateTriangles:0,framePairs:0};
function eligibleFactor(N) {
  let n=N;
  for(let p=3;p*p<=n;p+=2)while(n%p===0) {
    if(p%4===3)return p;
    n/=p;
  }
  check(n%4===3,"final prime");return n;
}
function isPrime(p){if(p<2)return false;for(let j=2;j*j<=p;j++)if(p%j===0)return false;return true;}
for(let c=1n;c<=320n;c++) {
  let s=1n,e=0;C.coefficients++;
  for(let k=1;k<=4;k++) {
    const N=4n*c*s*s-1n;
    if(N>1000000000n){C.factorTargetsAboveLimit++;break;}
    const p=BigInt(eligibleFactor(Number(N))),r=2n*c*s;
    check(isPrime(Number(p))&&p%4n===3n&&N%p===0n&&s%p!==0n,"fresh inert prime");
    check(r%p!==0n&&(r*r-c)%p===0n&&p<=4n*c*s*s,"square root and size");
    const old=s;s*=p;e=1+3*e;
    check(s<=4n*c*old**3n && s<=(4n*c)**BigInt(e) && 2*e+1===3**k,"inductive budget");
    C.primeSteps++;C.largestFactored=Math.max(C.largestFactored,Number(N));C.largestPrime=Math.max(C.largestPrime,Number(p));
  }
}
function squarefree(n) {
  for(let p=2n;p*p<=n;p++)while(n%(p*p)===0n)n/=p*p;
  return n;
}
for(const c of [1n,2n,3n,5n,6n,7n,11n,17n,31n,47n,59n,71n,91n,143n,227n,319n])for(let shift=0;shift<4;shift++){
  const X=Array.from({length:12},(_,i)=>[BigInt((7*i+3*shift)%19-9),BigInt((i*i+shift*i)%23-11)]);
  const L=(a,b)=>(a[0]-b[0])**2n+c*(a[1]-b[1])**2n;
  for(let i=0;i<X.length;i++)for(let j=i+1;j<X.length;j++)for(let k=j+1;k<X.length;k++) {
    const [o,u,v]=[X[i],X[j],X[k]],A=L(u,o),B=L(v,o),K=L(u,v),g=4n*A*B-(A+B-K)**2n;
    const delta=(u[0]-o[0])*(v[1]-o[1])-(u[1]-o[1])*(v[0]-o[0]);
    check(g===c*(2n*delta)**2n,"discriminant square class");C.areaTriangles++;
    if(!delta)continue;
    check(squarefree(g)===c,"squarefree coefficient");C.nondegenerateTriangles++;
    const frame=x=>{const p=L(x,o)-L(x,u),q=L(x,o)-L(x,v);return [2n*A*q-(A+B-K)*p,2n*delta*p];};
    for(let s=1;s<X.length;s++) {
      const a=frame(X[s-1]),b=frame(X[s]);
      check((a[0]-b[0])**2n+c*(a[1]-b[1])**2n===4n*A*g*L(X[s-1],X[s]),"metric");C.framePairs++;
    }
  }
}
console.log(JSON.stringify(C,null,2));