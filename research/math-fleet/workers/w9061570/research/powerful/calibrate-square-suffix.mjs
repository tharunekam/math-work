import { readFile } from "node:fs/promises";
import assert from "node:assert/strict";
function calibrateSquareTail(source, maximumSamples=1200) {
  // Manufacture a true decimal prefix equation from any prescribed prime tail.
  // Solve F*product = suffix (mod 10^width); the chosen F is large enough
  // that all square-interval probes are exercised directly.
  const patched=source.replace("export function","function").replace(
    '  walk(0,2n**BigInt(firstExponent),BigInt("2"+firstExponent),2);',
    '  return {jump,parseTail,widths,result};');
  const api=eval("("+patched+")")(2);
  function inverse(a,m){let r=m,t=0n,v=a,x=1n;
    while(v){const q=r/v;[r,v]=[v,r-q*v];[t,x]=[x,t-q*x];}
    if(r!==1n)throw Error("denominator not invertible");return (t%m+m)%m;}
  const primes=[37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,151,193,257,509,1009,5003,10007,39989,40009,99991,999983,1000003,10000019];
  const cases={attempted:0,planted:0,with_four:0,above_40000:0,up_to_three:0};
  function test(blocks){
    if(cases.planted>=maximumSamples)return;
    cases.attempted++;
    let m=1n,word="";for(const [p,e]of blocks){m*=BigInt(p)**BigInt(e/2);word+=String(p)+e;}
    const prod=m*m,w=10n**BigInt(word.length);
    if(prod>=150000n*w)return;
    const residue=BigInt(word)*inverse(prod,w)%w,F=residue+10n**170n;
    const N=F*prod,C=N/w;
    if(N%w!==BigInt(word))throw Error("synthetic prefix construction");
    const oldCount=api.result.fixed.length;
    if(!api.jump(F,C,31))throw Error("unexpected synthetic long interval");
    if(!api.result.fixed.slice(oldCount).some(x=>x[3]===String(N)))throw Error("planted equality missed");
    cases.planted++;if(blocks.some(b=>b[1]===4))cases.with_four++;
    if(blocks.at(-1)[0]>40000)cases.above_40000++;if(blocks.length===3)cases.up_to_three++;
  }
  for(const q of primes)test([[q,2]]);
  for(const a of primes)for(const q of primes)if(a<q&&a<40000)for(const e of [2,4])test([[a,e],[q,2]]);
  for(const a of primes)for(const b of primes)for(const q of primes)if(a<b&&b<q&&b<40000)test([[a,2],[b,2],[q,2]]);
  return cases;
}
const source=await readFile(new URL("./even-powerful.mjs",import.meta.url),"utf8");
const result=calibrateSquareTail(source);
assert.deepEqual(result,{attempted:1587,planted:1200,with_four:259,above_40000:157,up_to_three:415});
console.log(JSON.stringify(result));
