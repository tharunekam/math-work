"use strict";
function fibPair(n) {
  if (!n) return [0n, 1n];
  const [a,b] = fibPair(Math.floor(n/2));
  const c=a*(2n*b-a), d=a*a+b*b;
  return n%2 ? [d,c+d] : [c,d];
}
function primitiveLucas(S,mode) {
  const primes = mode === 3 ? [3,...S] : S.slice();
  let numerator=1n, denominator=1n;
  for (let mask=0;mask<2**primes.length;mask++) {
    let n=1, omitted=primes.length;
    for(let i=0;i<primes.length;i++) if(mask&(1<<i)) {n*=primes[i];omitted--;}
    const [a,b]=fibPair(n), L=2n*b-a;
    if(omitted%2) denominator*=L; else numerator*=L;
  }
  if(numerator%denominator!==0n) throw Error("nonintegral primitive part");
  return numerator/denominator;
}
function integerGcd(a,b) {while(b) [a,b]=[b,a%b];return a<0n?-a:a;}
function proveSmallPrime(p) {
  if(p<2n) return false;
  if(!(p%2n)) return p===2n;
  for(let i=3n;i*i<=p;i+=2n) if(p%i===0n) return false;
  return true;
}
function floorLog(n,base) {
  if(n<1n || base<2n)throw Error("integer logarithm domain");
  let lo=0,hi=1;
  while(base**BigInt(hi)<=n){lo=hi;hi*=2;}
  while(hi-lo>1){const mid=Math.floor((hi+lo)/2);if(base**BigInt(mid)<=n)lo=mid;else hi=mid;}
  return lo;
}
function prepare(base) {
  const initial=primitiveLucas(base.S,base.mode);
  let Q=initial;
  const removed=[];
  for(const val of base.lucas_hits){
    const p=BigInt(val);
    if(!proveSmallPrime(p)) continue;
    let exponent=0;
    while(Q%p===0n){Q/=p;exponent++;}
    if(exponent)removed.push({prime:val,exponent});
  }
  return {Q,initial,removed};
}
function verifyInterval(base,count,block,product) {
  if(base.start!==1||count<=0||!Number.isSafeInteger(count))throw Error("wrong interval");
  const {Q,initial,removed}=prepare(base);
  const step=BigInt(base.H),lo=step*BigInt(base.end+1)+1n,hi=lo+step*BigInt(count);
  const {residue}=product(Q,lo,step,count,block);
  const G=integerGcd(Q,BigInt(residue));
  const middle=floorLog(G,lo),tail=floorLog(Q/G,hi);
  return {S:base.S,mode:base.mode,baseline_end:base.end,additional_count:count,
    first:String(lo),next:String(hi),primitive_digits:String(initial).length,primitive:String(initial),
    removed,residual:String(Q),block,product_residue:residue,gcd:String(G),
    middle_factor_bound:middle,tail_factor_bound:tail,cap:removed.length+middle+tail,
    original_cap:base.cap};
}
module.exports={primitiveLucas,integerGcd,proveSmallPrime,floorLog,prepare,verifyInterval};
if(require.main===module){
 const fs=require("node:fs"), path=require("node:path");
 const {progressionProduct}=require("./fast-residual-progression.cjs");
 const read=name=>JSON.parse(fs.readFileSync(path.join(__dirname,name),"utf8"));
 const screens=read("high-support-complete-308.json").files.flatMap(read);
 for(const file of process.argv.slice(2)){const cert=read(file),base=screens.find(z=>z.S.join()===cert.S.join()&&z.mode===cert.mode);
  const fresh=verifyInterval(base,cert.additional_count,cert.block,progressionProduct);
  if(JSON.stringify(fresh)!==JSON.stringify(cert))throw Error("product mismatch");console.log(file,fresh.cap,fresh.gcd);}
}
