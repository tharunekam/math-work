"use strict";
function verify() {
  const primes=[2,3,5,7,11,13,17,19], w=11;
  const fib=[0,1];for(let i=2;i<=12;i++)fib.push(fib[i-1]+fib[i-2]);
  const shifts=new Set(); for(let i=2;i<fib.length;i++)for(let j=2;j<fib.length;j++)if((fib[i]%2||fib[j]%2)&&fib[i]+fib[j]**2<=300)shifts.add(fib[i]+fib[j]**2);
  const ds=[...new Set([...shifts].flatMap(x=>[...shifts].map(y=>x-y)))].filter(d=>d!==0&&Math.abs(d)<=8).sort((a,b)=>a-b);
  const intervals=[[101,1400],[1421,2603]], ts=[[1,2],[1,3],[2,3]];
  let cases=0,integerRows=0,crtBranches=0,bonferroniChecks=0,markovChecks=0,primeRows=0;
  const mod=(x,p)=>((x%p)+p)%p;
  const isprime=m=>{if(m<2)return false;for(let p=2;p*p<=m;p++)if(m%p===0)return false;return true};
  const primeCount = [0,0];
  for(let ii=0;ii<intervals.length;ii++){const [lo,hi]=intervals[ii];for(let m=lo;m<=hi;m++)if(isprime(m))primeCount[ii]++;}
  for(const d of ds)for(const [u,v] of ts)for(const [lo,hi] of intervals){
    const n=primes.length, D=BigInt(v), scale=D**BigInt(n);
    const rows=primes.map(p=>Array.from({length:p},(_,r)=>r===0?v:p>w&&mod(r*r-d,p)===0?v-u:0));
    const coeff=Array(n+1).fill(0n), directCoeff=Array(n+1).fill(0n);
    let direct=0n, primeMoment=0n; const histogram=Array(n+1).fill(0n);
    for(let m=lo;m<=hi;m++){
      const f=rows.map((r,i)=>BigInt(r[m%primes[i]]));
      let prod=1n;for(const h of f)prod*=D-h;direct+=prod;
      const e=Array(n+1).fill(0n);e[0]=1n;let j=0;
      for(const h of f){j++;for(let k=j;k>=1;k--)e[k]+=h*e[k-1];}
      for(let k=0;k<=n;k++)directCoeff[k]+=e[k]*(D**BigInt(n-k));
      if(isprime(m)){primeRows++;let count=0;for(const p of primes)if(p>w&&mod(m*m-d,p)===0)count++;histogram[count]++;const expected=BigInt(u)**BigInt(count)*D**BigInt(n-count);if(prod!==expected)throw Error("prime product");primeMoment+=prod;}
      integerRows++;
    }
    // Separate CRT enumeration, without walking integers in the interval.
    function rec(i,r,M,weight,k){
      if(i===n){const count=Math.floor((hi-r)/M)-Math.floor((lo-1-r)/M);coeff[k]+=weight*BigInt(count)*D**BigInt(n-k);crtBranches++;return;}
      rec(i+1,r,M,weight,k);
      const p=primes[i];for(let s=0;s<p;s++){const a=rows[i][s];if(!a)continue;let j=0;while((r+M*j)%p!==s)j++;rec(i+1,r+M*j,M*p,weight*BigInt(a),k+1);}
    }
    rec(0,0,1,1n,0);
    let partial=0n;
    for(let k=0;k<=n;k++){
      if(coeff[k]!==directCoeff[k])throw Error("CRT coefficient mismatch");
      partial+=(k%2?-1n:1n)*coeff[k];
      if(k%2?partial>direct:partial<direct)throw Error("Bonferroni failure");bonferroniChecks++;
    }
    if(partial!==direct||primeMoment>direct)throw Error("full moment");
    let cumulative=0n;
    for(let k=0;k<=n;k++){
      cumulative+=histogram[k];
      const thresh=BigInt(u)**BigInt(k)*D**BigInt(n-k);
      if(cumulative*thresh>primeMoment)throw Error("Markov");markovChecks++;
    }
    cases++;
  }
  return {scope:"Finite exact integer replay only; not analytic or Lean acceptance",primes,w,displacements:ds,intervals,weights:ts,cases,integerRows,crtBranches,bonferroniChecks,markovChecks,primeRows,primeCount,result:"PASS"};
}
console.log(JSON.stringify(verify(),null,2));
