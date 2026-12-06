/* Exact arithmetic checks of the affine CRT, independent of the Lean proof. */
function check() {
  const primes = [2n, 3n, 5n, 7n, 11n, 13n, 17n, 19n];
  function gcd(a,b) { while(b) [a,b]=[b,a%b]; return a; }
  function inverse(a,m) {
    if (m === 1n) return 0n;
    let [r0,r1,b0,b1]=[a,m,1n,0n];
    while (r1) {
      const k=r0/r1;
      [r0,r1,b0,b1]=[r1,r0%r1,b1,b0-k*b1];
    }
    if(r0 !== 1n) throw Error("noninvertible multiplier");
    return (b0%m+m)%m;
  }
  let pairs=0, residueTests=0, transferred=0, costTests=0, multiplierTests=0;
  for (const x of [0n,1n,2n,3n,5n,7n,11n,13n,17n,19n]) {
    const S=primes.filter(p=>p<=x);
    const P=S.reduce((a,b)=>a*b,1n);
    for(let s=0n;s<=31n;s++) for(let B=0n;B<=24n;B++) {
      if(gcd(B,s)!==1n) continue;
      pairs++;
      const D=S.filter(p=>B%p!==0n).reduce((a,b)=>a*b,1n);
      const u=inverse(B*B,D), t=s*B*u;
      for (const p of S) {
        if ((s%p===0n || B%p===0n) && t%p!==0n) throw Error("alignment");
        if (B%p!==0n && (B*t)%p!==s%p) throw Error("transport");
      }
      for(let q=0n;q<=40n;q++){
        residueTests++;
        if(gcd(t+q,P)===1n) {
          if(gcd(s+B*q,P)!==1n) throw Error("lost survivor");
          transferred++;
        }
      }
    }
    for(let M=1n;M<=6n;M++) for(let s=0n;s<=100n;s++) {
      const small=S.filter(p=>M*p<=x);
      const B=small.filter(p=>s%p!==0n).reduce((a,b)=>a*b,1n);
      if(B<=0n || gcd(B,s)!==1n || small.some(p=>s%p!==0n && B%p!==0n)) throw Error("cost");
      const smallProduct=small.reduce((a,b)=>a*b,1n);
      if(B*gcd(smallProduct,s)!==smallProduct) throw Error("gcd formula");
      for(let multiplier=0n;multiplier<=24n;multiplier++) {
        const aligned=small.every(p=>s%p===0n || multiplier%p===0n);
        if(aligned!==(multiplier%B===0n)) throw Error("divisibility characterization");
        multiplierTests++;
      }
      costTests++;
    }
  }
  return {pairs,residueTests,transferred,costTests,multiplierTests};
}
console.log(JSON.stringify(check()));
