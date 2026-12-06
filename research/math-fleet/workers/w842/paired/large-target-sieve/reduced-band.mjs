import assert from "node:assert/strict";
import {pathToFileURL} from "node:url";
import {alignedBound,checkWindow} from "./aligned-wheel.mjs";
import {isPrime} from "./field-directions.mjs";

export function verifyReducedBand() {
  const small=[2,3,5,7,11,13,17,19];
  const primes=[1301,1303,1307,1319,1321];
  const width=18432, maxAnchor=primes.at(-1), q=24348673;
  const minimum=maxAnchor*(q+width)+2;
  const previousMinimum=59005785927;
  const wheel=alignedBound(width,maxAnchor,small);
  assert.deepEqual([wheel.period,wheel.otherPrimes,wheel.minimum,wheel.maximum,wheel.worstStart],
    [9699690,207,1,77,2412]);
  const direct=[0,1,2412,4849845,9699689].map(s=>checkWindow(s,width,maxAnchor,small));
  assert.deepEqual(direct.map(r=>r.lower),[46,46,1,36,47]);
  assert.ok(primes.every(isPrime) && isPrime(q));
  assert.equal(minimum,32188945707);
  assert.ok(q>=maxAnchor*width && q*q>previousMinimum);
  const primeProduct=primes.reduce((product,p)=>product*BigInt(p),1n);
  assert.ok(primeProduct>1300n*BigInt(previousMinimum));
  const margins=primes.map(a=>(a-1300)*minimum-a*(a*width+1));
  assert.ok(margins.every(x=>Number.isSafeInteger(x) && x>0));
  const farSlack=k=>2*k*k-3246*k+4550;
  assert.equal(farSlack(1623),4550);
  assert.ok(farSlack(1624)>farSlack(1623));
  assert.equal(farSlack(1625)-2*farSlack(1624)+farSlack(1623),4);
  assert.ok(minimum>1622*1621/2);
  return {minimum,previousMinimum,width,q,primes,primeProduct:String(primeProduct),margins,wheel,direct};
}

if (process.argv[1] && import.meta.url===pathToFileURL(process.argv[1]).href) {
  console.log(JSON.stringify(verifyReducedBand(),null,2));
}
