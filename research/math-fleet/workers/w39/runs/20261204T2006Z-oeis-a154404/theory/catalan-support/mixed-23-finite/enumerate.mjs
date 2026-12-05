import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
function mixedSixCensus(depth=21,lastDigit=120){
  if (depth<2||depth>28||lastDigit<depth) throw Error("bad exponent range");
  const powers=[1n];for(let i=1;i<=lastDigit;i++)powers.push(powers[i-1]*3n);
  const cap=2*Number(powers[depth-1]), mod=powers[lastDigit],hist=new Array(lastDigit).fill(0);
  const periods=new Array(depth+1),steps=new Array(depth+1);periods[1]=2;steps[1]=4n;
  for(let i=2;i<=depth;i++){periods[i]=3*periods[i-1];const t=steps[i-1];steps[i]=((t*t)%mod*t)%mod}
  const good=[],unresolved=[],lowCounts=new Array(depth+1).fill(0);
  function explore(d,k,residue){
    const trit=Number((residue-1n)/powers[d-1]%3n);
    if(trit===2){hist[d-1]+=cap/periods[d];return}
    lowCounts[d]++;
    if(d<depth){
      let y=residue;
      for(let i=0;i<3;i++){
        explore(d+1,k+i*periods[d],y);
        if(i<2)y=(y*steps[d])%mod;
      }
      return;
    }
    if(k===0){k=cap;residue=steps[depth]}
    let y=(residue-1n)/powers[d];
    for(let j=d;j<lastDigit;j++){
      if(y%3n===2n){hist[j]++;return}
      y/=3n;
    }
    if(k>lastDigit*2){unresolved.push(k);return}
    const exact=(1n<<BigInt(k))-1n;
    if(exact>=mod){unresolved.push(k);return}
    let z=exact;while(z>0n){if(z%3n===2n)throw Error("terminal check mismatch");z/=3n}
    good.push(k);
  }
  explore(1,0,1n);explore(1,1,2n);
  for(let d=1;d<=depth;d++)if(lowCounts[d]!==2**d)throw Error("incomplete ternary frontier");
  if(hist.reduce((a,b)=>a+b,0)+good.length+unresolved.length!==cap)throw Error("coverage sum");
  good.sort((a,b)=>a-b);unresolved.sort((a,b)=>a-b);
  return {exponentLower:1,exponentUpper:cap,enumerationDepth:depth,maxTernaryDigitsTested:lastDigit,
    indexForm:"t = 2^k - 1",otherPrimes:[2,3],lowWordCounts:lowCounts.slice(1),
    firstForbiddenDigitHistogram:Object.fromEntries(hist.map((n,j)=>[j,n]).filter(e=>e[1])),
    exceptionalExponents:good,exceptionalIndices:good.map(k=>String((1n<<BigInt(k))-1n)),unresolved};
}
const expected = JSON.parse(readFileSync(new URL('./receipt.json', import.meta.url)));
const actual = mixedSixCensus();
assert.deepEqual(actual, expected);
console.log(JSON.stringify({exponents: actual.exceptionalExponents, unresolved: actual.unresolved.length}));
