"use strict";

function verifyPrefixWords() {
  const pow = e => 1n << BigInt(e);
  function assert(value, label) { if (!value) throw Error(label); }
  function bits(x) {
    const result = [];
    for(let j=0; x; ++j,x>>=1n) if(x&1n) result.push(j);
    return result;
  }
  function elementaries(xs) {
    let one=0n,two=0n,three=0n,squares=0n;
    for(const e of xs) {
      const w=pow(e);
      three+=two*w; two+=one*w; one+=w; squares+=w*w;
    }
    return {one,two,three,squares};
  }
  function delta(a) {
    const t=elementaries(bits(a)), p=elementaries(bits(3n*a));
    return p.squares-6n*t.squares-3n*a*a;
  }
  function valuation(a) {
    assert(a!==0n,"valuation of zero");
    let k=0;
    while((a&1n)===0n) {a>>=1n; ++k;}
    return k;
  }
  function ordinaryPrefix(r,a) {
    const M=pow(r), t=elementaries(bits(a)), u=(3n*a)%(4n*M);
    const p=elementaries(bits(u));
    const G=(3n*a-u)/M+12n*t.two-2n*p.two;
    const E=60n*t.three-6n*p.three;
    assert(G%4n===0n,"ordinary next block must start above its linear prefix");
    const Y=BigInt.asUintN(2*r+1,G+M*(E-2n*u*G));
    const P=bits(u).map(j=>r+j).concat(bits(Y).map(j=>2*r+j));
    assert(new Set(P).size===P.length && P.every(j=>j<4*r+1),"prefix range");
    return P;
  }
  function weightedMod(start, exponents, precision) {
    const es=[1n], modulus=pow(precision);
    for(const e of exponents) {
      const w=pow(e)%modulus;
      es.push(0n);
      for(let j=es.length-1;j>0;--j) es[j]=(es[j]+w*es[j-1])%modulus;
    }
    let weight=1n, total=0n;
    for(let j=0;j<es.length;++j) {
      if(j) weight=weight*BigInt(start+j-1)%modulus;
      total=(total+weight*es[j])%modulus;
    }
    return total;
  }
  const tests={isometryPairs:0,bijectiveWidths:0,uniqueWordImages:0,wordComparisons:0,
    narrowValuations:0,densityImplications:0,longRunMasks:0,weakCardinalityCandidates:0};
  const sum=xs=>xs.reduce((s,i)=>s+i,0);
  const fact=[1n];
  for(let j=1;j<200;++j) fact[j]=fact[j-1]*BigInt(j);
  assert(delta(7n)===0n,"consecutive triple");
  const ds=[];
  for(let a=1;a<512;a+=2) ds.push(delta(BigInt(a)));
  for(let x=0;x<ds.length;++x) for(let y=0;y<x;++y) {
    assert(valuation(ds[x]-ds[y])===2+valuation(BigInt(x-y)),"pair isometry");
    ++tests.isometryPairs;
  }
  for(let r=1;r<=17;++r) {
    const M=pow(r),B=r-1,N=Number(M),seen=new Uint8Array(N/2),l=Math.ceil((r+1)/3);
    const twoL=BigInt(2*r*(1+3*l)+2*l*l);
    const nmax=r-l;
    const twoT=BigInt(4*r*nmax-nmax*(nmax+1));
    assert(twoL-twoT>=BigInt(6*r),"density sum lower bound");
    for(let z=1;z<N;z+=2) {
      const a=BigInt(z), d=delta(a), n=bits(a).length, p=bits(3n*a);
      const q=bits(BigInt.asUintN(B,d/4n)), image=Number(BigInt.asUintN(B,d/4n));
      assert(!seen[image],"injectivity modulo the width");
      seen[image]=1; ++tests.uniqueWordImages;
      if(a!==7n) {
        assert(valuation(d)===1+valuation(a-7n),"root valuation");
        ++tests.narrowValuations;
      }
      if(n<=r-l && p.length>=l+1 && q.length>=l) {
        const pe=p.map(j=>r+j).concat(q.map(j=>2*r+2+j));
        const se=bits(a).map(j=>r+j), c=pe.length;
        assert(c>=n+2 && sum(pe)>sum(se),"density exclusion");
        ++tests.densityImplications;
      }
      const positions=bits(a), maximal=positions.at(-1)+1===r;
      const long=positions.every((e,j)=>positions[j-1]===e-1||positions[j+1]===e+1);
      if(maximal && long) {
        const holes=positions.filter((e,j)=>j>0 && positions[j-1]===e-2).map(e=>r+e);
        const d=holes.length;
        assert(p.length===n-d,"overlapping run counts");
        assert(sum(p.map(j=>r+j))-sum(positions.map(j=>r+j))===n+holes.reduce((s,u)=>s+1-u,0),"run exponent sums");
        ++tests.longRunMasks;
      }
      if(maximal && n>=3 && n%2===1 && positions.some((e,j)=>positions[j+1]===e+1)) {
        const pe=ordinaryPrefix(r,a);
        let c=pe.length,L=sum(pe);
        if(c%2===0) {++c;L+=4*r+1;}
        const S=sum(positions.map(j=>r+j));
        const possible=(M-1n)*fact[c]*pow(L)<M*(fact[n+2]/2n)*pow(S);
        if(possible) {
          ++tests.weakCardinalityCandidates;
          assert(a===7n,"unexpected survivor in displayed finite experiment");
        }
      }
    }
    assert(seen.every(v=>v===1),"surjectivity modulo the width");
    ++tests.bijectiveWidths;
  }
  for(let r=1;r<=12;++r) for(let z=0;z<512;++z) {
    const a=BigInt(z), wide=(a<<BigInt(r+3)) | ((37n*a+11n)%pow(r+2));
    for(const mask of [a,wide]) {
      const pe=ordinaryPrefix(r,mask), precision=4*r+1;
      assert(weightedMod(1,pe,precision)===weightedMod(3,bits(mask).map(j=>r+j),precision),"ordinary/exceptional word mismatch");
      ++tests.wordComparisons;
    }
  }
  return {version:1, arithmetic:"BigInt", narrowMaskWidths:[1,17], widestWordChecks:
    {cutoffRange:[1,12],seedsPerCutoff:512,wideAndUnshifted:true}, tests};
}

if(typeof module!=="undefined" && require.main===module)
  process.stdout.write(JSON.stringify(verifyPrefixWords(),null,2)+"\n");
