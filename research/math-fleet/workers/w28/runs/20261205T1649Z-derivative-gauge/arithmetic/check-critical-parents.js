'use strict';

/* Alternate verifier for the largest signed parent bins. No sorted halves,
   coarse inverse candidate, or modular primality reconstruction is used.
   Run: node check-critical-parents.js critical-parent-enumeration.json */
function checkCriticalParents(receipt, targets) {
  function prime(n) {
    if(n<2) return false;
    for(let d=2;d*d<=n;d++) if(n%d===0)return false;
    return true;
  }
  function gcd(a,b) {
    while(b){const r=a%b;a=b;b=r;}
    return a;
  }
  function verify(row) {
    const q=row.Q,b=row.B,h=BigInt(row.H),P=BigInt(q),pmax=Math.floor(5*q/4);
    const low=[],high=[];
    for(let p=5;p<=b;p++) if(prime(p))low.push(BigInt(p));
    for(let p=q;p<=pmax;p++) if(prime(p))high.push(BigInt(p));
    const A=BigInt(row.commonOddsDenominator), n=low.length;
    let factor1=1n,factor2=1n;
    for(const p of low) factor1*=p-1n;
    for(const p of high){const z=p-1n;factor2=(factor2/gcd(factor2,z))*z;}
    if(factor1*factor2!==A)throw Error('common denominator mismatch');

    /* Suffix product of all remaining Euler factors. For fixed prefix, every
       possible completion lies between that lower product and the prefix. */
    const den=[1n],num=[1n];
    for(let i=n-1;i>=0;i--){den.unshift(den[0]*low[i]);num.unshift(num[0]*(low[i]-1n));}
    const lowerN=3n*h-16n,upperN=3n*h+16n,wholeD=4n*h;
    const maxp=high[high.length-1],minp=high[0];
    const counts=Array(8).fill(0),weights=Array(8).fill(0n);
    const ints=Array(8).fill(0),intWeights=Array(8).fill(0n);
    let visits=0,terminalParents=0,completePairs=0;
    function visit(i,m,f) {
      visits++;
      /* The largest possible completed full ratio still below the window,
         or the smallest possible completed full ratio at/above it. */
      if(f*(maxp-1n)*wholeD < m*maxp*lowerN) return;
      if(f*num[i]*(minp-1n)*wholeD >= m*den[i]*minp*upperN) return;
      if(i<n) {
        visit(i+1,m,f);
        visit(i+1,m*low[i],f*(low[i]-1n));
        return;
      }
      terminalParents++;
      for(const p of high) {
        completePairs++;
        const d=4n*m*p;
        const v=h*(4n*f*(p-1n)-3n*m*p);
        if(v < -4n*d || v >= 4n*d)continue;
        let j=-4;
        while(v >= BigInt(j+1)*d)j++;
        const idx=j+4,w=A/(f*(p-1n));
        counts[idx]++;weights[idx]+=w;
        if(4n*f%(4n*f-3n*m)===0n){ints[idx]++;intWeights[idx]+=w;}
      }
    }
    if(high.length)visit(0,1n,1n);
    for(let i=0;i<8;i++) {
      const a=row.bins[i];
      if(counts[i]!==a.hits||weights[i]!==BigInt(a.oddsNumerator)
         ||ints[i]!==a.integralHits||intWeights[i]!==BigInt(a.integralOddsNumerator))
        throw Error('DFS disagreement at '+q+','+b+','+i);
    }
    return {Q:q,B:b,visits,terminalParents,completePairs,hits:counts,
            exactNumeratorsAndIntegerStrataMatch:true};
  }
  return targets.map(([q,b])=>{
    const row=receipt.rows.find(r=>r.Q===q&&r.B===b);
    if(!row)throw Error('missing requested row');
    return verify(row);
  });
}
function checkMertens(receipt) {
  const scale=BigInt(receipt.mertensDenominator), tests=[];
  for(const limit of [4096,10000,65536]) {
    let num=1n,den=1n,count=0;
    for(let p=2;p<=limit;p++) {
      let test=true;
      for(let d=2;d*d<=p;d++)if(p%d===0){test=false;break;}
      if(test){num*=BigInt(p-1);den*=BigInt(p);count++;}
    }
    const saved=receipt.factors[limit];
    if(BigInt(saved.lower)*den>num*scale || BigInt(saved.upper)*den<num*scale || saved.primeCount!==count)
      throw Error('Mertens enclosure mismatch at '+limit);
    tests.push({H:limit,primeCount:count,exactProductBracketed:true});
  }
  return tests;
}
const targets=[[256,22],[2401,79],[4096,107],[10000,133],[16384,128]];
if(typeof module!=='undefined')module.exports={checkCriticalParents,checkMertens,targets};
if(typeof require!=='undefined'&&require.main===module){
  const receipt=JSON.parse(require('fs').readFileSync(process.argv[2],'utf8'));
  process.stdout.write(JSON.stringify({dfs:checkCriticalParents(receipt,targets),mertens:checkMertens(receipt)})+'\n');
}
