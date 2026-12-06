"use strict";

function verifyWideTails() {
  function check(ok,message) { if(!ok)throw new Error(message); }
  function mod(x,m) { return (x%m+m)%m; }
  function pop(x) { return x.toString(2).split("1").length-1; }
  function scatter(x) {
    let n=0n,w=1n;
    while(x) { if(x&1n)n+=w; x>>=1n;w<<=2n; }
    return n;
  }
  function positions(x) {
    const out=[];
    for(let i=0;x;i++,x>>=1n)if(x&1n)out.push(i);
    return out;
  }
  function mask(xs,shift=0) {
    return xs.reduce((a,e)=>a+(1n<<BigInt(e-shift)),0n);
  }
  function moment(xs,start,modulus) {
    const elementary=[1n];
    for(const e of xs) {
      const weight=(1n<<BigInt(e))%modulus;
      elementary.push(0n);
      for(let j=elementary.length-1;j>0;j--)
        elementary[j]=(elementary[j]+weight*elementary[j-1])%modulus;
    }
    let rising=1n,total=1n;
    for(let j=1;j<elementary.length;j++) {
      rising=(rising*BigInt(start+j-1))%modulus;
      total=(total+rising*elementary[j])%modulus;
    }
    return total;
  }
  let carryChecks=0,wrappedChecks=0;
  for(let width=1;width<=10;width++) {
    const modulus=2**width;
    const counts=new Uint8Array(modulus),runs=new Uint8Array(modulus),low=new Uint8Array(modulus);
    for(let i=1;i<modulus;i++) {
      counts[i]=counts[i>>1]+(i&1);
      low[i]=(i&1)?low[i>>1]+1:0;
      runs[i]=Math.max(low[i],runs[i>>1]);
    }
    for(let x=0;x<modulus;x++)for(let y=0;y<modulus;y++) {
      check(counts[(x+y)%modulus]>=counts[x]-runs[x]*counts[y],"carry loss");
      carryChecks++;
      if(x+y>=modulus)wrappedChecks++;
    }
  }
  const denominator=693547n, numerator=-2241400n, base=128n;
  let inverse=1n;
  while(denominator*inverse%base!==1n)inverse++;
  let state=numerator, bits="", states=[], cumulative=[0];
  for(let j=0;j<6+2*254;j++) {
    states.push(state);
    const digit=mod(state*inverse,base);
    cumulative.push(cumulative[j]+pop(digit));
    bits+=digit.toString(2).padStart(7,"0").split("").reverse().join("");
    state=(state-denominator*digit)/base;
  }
  check(states[6]===states[260] && state===states[6],"stationary period");
  check(bits.slice(42,1820)===bits.slice(1820),"bit period");
  const longest=Math.max(...bits.split("0").map(x=>x.length));
  check(longest===9 && bits.slice(42,1820).includes("0"),"run bound");
  const cycleOnes=cumulative[260]-cumulative[6];
  check(cycleOnes===886,"period population");
  // 254*(1-2*m)+886*(m-259) bounds 254*lambda from below.
  check(254*(1-2*2048)+886*(2048-259)>=254*2048 && 886-2*254>=254,"all-m inequality");
  let prefixChecks=0,contaminatedWords=0,wrapWords=0,wideTailCases=0;
  for(let m=1;m<=7;m++) {
    const U=1n<<BigInt(7*m);
    const core=59n*(U-1n)/127n;
    const quadratic=scatter(3n*core)-6n*scatter(core)-3n*core*core;
    const fixed=mod(quadratic,U);
    check(mod(quadratic*denominator-numerator,U)===0n,"limiting coefficient");
    for(const R of [7*m,7*m+2,7*m+5]) {
      const M=1n<<BigInt(R), precision=2*R+7*m, modulus=1n<<BigInt(precision);
      const lowPlaces=positions(core).map(j=>R+j);
      const candidates=[...new Set([R+7*m,R+7*m+1,2*R-1,2*R,2*R+1,
        2*R+2,2*R+7*m-1,2*R+7*m,4*R])].filter(j=>j>=R+7*m);
      for(let selection=0;selection<2**candidates.length;selection++) {
        const tail=candidates.filter((_,j)=>selection&(1<<j));
        const near=tail.filter(t=>t<2*R), far=tail.filter(t=>t>=2*R);
        const nearMask=core+mask(near,R);
        const ordinaryLow=3n*nearMask%M;
        const adjustment=3n*nearMask/M+3n*mask(far,2*R);
        const high=mod(fixed+adjustment,U);
        const ordinary=positions(ordinaryLow).map(j=>R+j).concat(positions(high).map(j=>2*R+j));
        check(moment(ordinary,1,modulus)===moment(lowPlaces.concat(tail),3,modulus),"forced ordinary word");
        check(pop(high)>=pop(fixed)-9*(2*tail.length+1),"damaged population");
        prefixChecks++;
        if(high!==fixed)contaminatedWords++;
        if(fixed+mod(adjustment,U)>=U)wrapWords++;
        if(far.length)wideTailCases++;
      }
    }
  }
  return {carryChecks,wrappedChecks,quadraticNumerator:String(numerator),quadraticDenominator:String(denominator),
    bitPeriod:1778,cycleOnes,longestOneRun:longest,fullPrefixChecks:prefixChecks,
    changedHighWords:contaminatedWords,wrappedHighWords:wrapWords,nonemptyWideTails:wideTailCases};
}

console.log(JSON.stringify(verifyWideTails(),null,2));
