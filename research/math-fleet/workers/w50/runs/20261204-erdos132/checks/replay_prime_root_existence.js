// Exact independent replay of the Schur construction, not a Lean verdict.
'use strict';
const assert = require('node:assert/strict');
const abs = x => x < 0n ? -x : x;
const evalp = (a,x) => a.reduceRight((v,c)=>v*x+c,0n);
const fac=n=>{let v=1n;for(let k=2n;k<=n;k++)v*=k;return v;};
const primeFactor=n=>{n=abs(n);if(n===0n)throw Error('zero');for(let k=2n;k*k<=n;k++)if(n%k===0n)return k;return n;};
let cases=0,congruences=0,primeRoots=0;
for(let d=1;d<=3;d++)for(let s=-4;s<=4;s++)for(let h=-3;h<=3;h++){
  const f=Array.from({length:d+1},(_,i)=>BigInt(i===d?(s%2===0?1:-1):(s*(i+1)+h)));
  let a=0n;while(evalp(f,a)===0n)a++;
  const c=evalp(f,a);
  for(const B of [2n,3n,4n,5n,6n,7n]){
    const m=fac(B);
    let t=1n,b=a+c*m*t,v=evalp(f,b);
    while(v===0n||v===c||v===-c){t++;b=a+c*m*t;v=evalp(f,b);}
    assert.equal(v%c,0n); const r=v/c; assert.equal((r-1n)%m,0n);
    congruences+=2; const p=primeFactor(r);
    assert(p>B);assert.equal(v%p,0n);
    const z=(b%p+p)%p;assert.equal(evalp(f,z)%p,0n);
    primeRoots++;cases++;
  }
}
console.log(JSON.stringify({cases,congruences,primeRoots,failures:0}));
