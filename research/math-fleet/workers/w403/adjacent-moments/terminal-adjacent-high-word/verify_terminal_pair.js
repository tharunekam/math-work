"use strict";

function verifyTerminalPair() {
  function equal(actual, expected, label) {
    if (actual !== expected) throw Error(label + ": " + actual + " != " + expected);
  }
  function pow(e) { return 1n << BigInt(e); }
  function positions(v) {
    const bits = [];
    for (let j = 0; v; ++j, v >>= 1n) if (v & 1n) bits.push(j);
    return bits;
  }
  function factorial(n) {
    let y = 1n;
    for (let i = 2; i <= n; ++i) y *= BigInt(i);
    return y;
  }
  function floorLog2(n) { return n.toString(2).length - 1; }
  function sum(numbers) { return numbers.reduce((a,b) => a+b,0); }
  function target(r,h) {
    const M = pow(r), H = pow(h);
    return 1n+3n*M+(9n+36n*M)*H+(24n+120n*M)*H*H;
  }
  // Keep the elementary symmetric polynomials of the prescribed ordinary weights.
  // The weighted sum is evaluated independently from the closed mask formulas.
  function weighted(weights, start, modulus) {
    let es = [1n];
    for (const w of weights) {
      es.push(0n);
      for (let j=es.length-1;j>0;--j) es[j]=(es[j]+w*es[j-1])%modulus;
    }
    let coeff=1n, total=0n;
    for (let j=0;j<es.length;++j) {
      if (j) coeff=coeff*BigInt(start+j-1)%modulus;
      total=(total+coeff*es[j])%modulus;
    }
    return total;
  }
  // The ordinary inverse is unique bit by bit because every nonconstant coefficient of W_2 is even.
  // Stop at the first overshoot, which excludes every completion.
  function greedyOvershoot(r,h) {
    const N=target(r,h), n=floorLog2(N)+2, row=Array(n+2).fill(1n);
    for (let e=1;e<=n;++e) {
      const w=pow(e);
      if (((N-row[1])&w)!==0n) {
        for(let d=1;d<row.length-1;++d) row[d]+=BigInt(d)*w*row[d+1];
        if (row[1]>N) return e;
      }
      if (row[1]===N) return null;
    }
    throw Error("greedy failed to terminate");
  }
  const comparisons={wordPairs:0,targetExpansions:0,bitCounts:0,smallBootstrap:0};
  const small=[];
  const examples=[];
  for(let r=1;r<=128;++r) {
    const M=pow(r), K=2*r+2, V=pow(K);
    const D=6n*M-1n, m=((V+78n*M-22n)/3n)%V;
    equal((V+78n*M-22n)%3n,0n,"integral second mask");
    const js=positions(D), ks=positions(m);
    const pe=[r,r+1,...js.map(j=>K+j),...ks.map(j=>2*K+j)];
    equal(new Set(pe).size,pe.length,"distinct");
    const expectedD=Array.from({length:r},(_,j)=>j).concat([r,r+2]);
    equal(js.toString(),expectedD.toString(),"first full mask");
    const baseE=(5*r*r+7*r+2)/2;
    equal(sum(pe.slice(0,2+js.length)),baseE+6*r+6,"first prefix sum");
    const q2=1n+6n*M+12n*M*M, q3=1n+9n*M+24n*M*M;
    equal(1n+D*q2,V*(6n+18n*M),"linear residue identity");
    const squareSum=js.reduce((t,j)=>t+pow(2*j),0n);
    equal(3n*squareSum,52n*M*M-1n,"mask square sum");
    equal(3n*(D*D-squareSum),56n*M*M-36n*M+4n,"quadratic correction");
    equal((3n*(6n+18n*M)+q3*(56n*M*M-36n*M+4n)-22n-54n*M)%V,0n,"second word source");
    equal((3n*m*(1n+6n*M)+22n+54n*M)%V,0n,"second word equation");
    for(const h of [3*K,3*K+9]) {
      const mod=pow(3*K);
      equal(weighted([M,pow(h),pow(h+1)],3,mod),target(r,h)%mod,"target evaluation");
      equal(weighted(pe.map(pow),1,mod),target(r,h)%mod,"independent prefix evaluation");
      comparisons.wordPairs++; comparisons.targetExpansions++;
    }
    const prefixCount=pe.length;
    const count=prefixCount+(prefixCount%2===0?1:0);
    const exponentSum=sum(pe)+(prefixCount%2===0?3*K:0);
    const bound=Math.ceil((exponentSum+floorLog2(factorial(count))-r-7)/2);
    if(r>=6) {
      const even=r%2===0;
      equal(ks.length,even?r+3:r,"second popcount");
      equal(sum(ks),even?r*r+3*r+5:r*r-1,"second offset sum");
      equal(count,even?2*r+7:2*r+5,"odd cardinal floor");
      equal(exponentSum,baseE+(even?5*r*r+25*r+23:5*r*r+16*r+11),"exponent bound");
      comparisons.bitCounts++;
    }
    if(r<=8) small.push({r,firstFeasible:bound,forced:prefixCount,oddFloor:count,exponentSum});
    if([11,16,32,64,128].includes(r)) examples.push({r,firstFeasible:bound});
    if(r<=4) {
      // A finite check bridges all exceptional small-r instances below the
      // uniform third-word cutoff, including the already known consecutive case.
      for(let h=r+1;h<3*K;++h) {
        if(greedyOvershoot(r,h)===null) throw Error("small exact hit");
        comparisons.smallBootstrap++;
      }
    }
  }
  return {version:1, target:"terminal adjacent exponents {r,h,h+1}",verifiedR:[1,128],comparisons,small,examples};
}

if (typeof module!=="undefined" && require.main===module)
  process.stdout.write(JSON.stringify(verifyTerminalPair(),null,2)+"\n");
