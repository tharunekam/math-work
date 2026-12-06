"use strict";

function verifyWideDensity() {
  const pow=k=>1n<<BigInt(k);
  const sum=x=>x.reduce((a,b)=>a+b,0);
  const tri=n=>n*(n+1)/2;
  function bits(x) {
    const s=[];
    for(let j=0;x;j++,x>>=1n) if(x&1n) s.push(j);
    return s;
  }
  function elementary2(a) {
    let first=0n,second=0n;
    for(const j of bits(a)) {const w=pow(j);second+=w*first;first+=w;}
    return second;
  }
  function delta(x) {return 12n*elementary2(x)-2n*elementary2(3n*x);}
  function check(value, label) {if(!value) throw Error(label);}
  const tests={conditionalWords:0,conditionalHistograms:0,maxMultiplicity:0,
    finiteParameters:0,exactMasksSampled:0,deterministicExclusions:0};
  for(let r=1;r<=11;r++) {
    const M=pow(r),B=r-1;
    for(let z=0n;z<16n;z++) {
      const hist=new Uint8Array(Number(M)/2);
      for(let x=1n;x<M;x+=2n) {
        const a=M*z+x,u=3n*a%(4n*M);
        const G=(3n*a-u)/M+12n*elementary2(a)-2n*elementary2(u);
        const shift=(3n*z+3n*x/M)/4n;
        const word=BigInt.asUintN(B,G/4n);
        check(word===BigInt.asUintN(B,delta(x)/4n+shift),"conditional translation");
        hist[Number(word)]++;
        ++tests.conditionalWords;
      }
      const maximum=Math.max(...hist);
      check(maximum<=2,"uniform domination");
      tests.maxMultiplicity=Math.max(tests.maxMultiplicity,maximum);
      ++tests.conditionalHistograms;
    }
  }
  let state=13652378n;
  function randomBitmask(k) {
    let x=0n;
    for(let i=0;i<k;i+=64) {
      state=BigInt.asUintN(64,state*6364136223846793005n+1442695040888963407n);
      x|=state<<BigInt(i);
    }
    return BigInt.asUintN(k,x);
  }
  for(let r=17;r<=128;++r) for(let g=17;g<=r;g++) {
    const lo=2*r+tri(2*r-1)-tri(r);
    const hi=tri(3*r)-tri(2*r+1);
    const ta=2*r+tri(3*r-g-1)-tri(r);
    check(lo+hi-ta===tri(3*r)-tri(3*r-g-1)-4*r-1,"weighted expectation identity");
    check(lo+hi-ta>=2*r*(g-1)-1,"weighted expectation lower bound");
    ++tests.finiteParameters;
    const M=pow(r), B=r-1;
    for(let i=0;i<3;i++) {
      const x=(randomBitmask(B)<<1n)|1n, z=randomBitmask(r-g);
      const a=x+z*M, p=bits(3n*x%M), shift=(3n*z+3n*x/M)/4n;
      const q=bits(BigInt.asUintN(B,delta(x)/4n+shift)), t=bits(a);
      const re=p.map(j=>r+j), he=q.map(j=>2*r+2+j), te=t.map(j=>r+j);
      const sl=sum(re),sh=sum(he),st=sum(te),c=p.length+q.length;
      const counts=8*p.length>=4*(r+1)-(g-1) &&
        8*q.length>=4*(r-1)-(g-1) && 8*t.length<=4*(2*r-g+1)+(g-1);
      const weights=4*sl>=2*lo-r*(g-1) && 4*sh>=2*hi-r*(g-1) &&
        4*st<=2*ta+r*(g-1);
      if(counts&&weights) {
        check(c>=t.length+2&&sl+sh>=st,"forced leading comparison");
        tests.deterministicExclusions++;
      }
      tests.exactMasksSampled++;
    }
  }
  return {version:1,arithmetic:"BigInt for all masks, exact small integers for exponents",
    histogramCutoffs:[1,11],histogramHighParts:[0,15],estimateCutoffs:[17,128],tests};
}

if(typeof module!=="undefined" && require.main===module)
  process.stdout.write(JSON.stringify(verifyWideDensity(),null,2)+"\n");
