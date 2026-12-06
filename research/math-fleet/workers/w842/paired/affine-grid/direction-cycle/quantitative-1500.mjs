import assert from "node:assert/strict";
import {pathToFileURL} from "node:url";

const triangle = n => n*(n-1)/2;

export function parameters1500(m) {
  assert.ok(Number.isSafeInteger(m) && m>=3 && m<=1000000000);
  const k=Math.ceil((1+Math.sqrt(1+8*m))/2);
  assert.ok(triangle(k-1)<m && m<=triangle(k));
  if (m<=809) return {m,prior:"checked lower range"};
  if (m<=triangle(k-1)+2) return {m,prior:"triangular plus one or two"};
  const S=k+1, r=Math.ceil(S/2), q0=9*S;
  const h=(m-1)%2===triangle(k)%2 ? 2 : 1;
  const omitted=m-h, base=4*q0;
  assert.ok(k>=41 && q0>=378 && triangle(k-1)<omitted);
  assert.notEqual(triangle(k)%2,omitted%2);
  assert.ok(triangle(S)-2*(r-1)>omitted);
  assert.ok(triangle(base-1)+2<1500*m);
  return {m,k,h,S,r,q0,base,omitted,cofiniteLimit:triangle(base-1)+2};
}

export function verify1500() {
  // Upper bound e < 68/25 from the partial series through 5!.
  assert.ok((163n*72n+7n)*25n < 68n*4320n);
  // 6q/(7q-1) <= 43/50 for q >= 43.
  assert.equal(6*43*50,(7*43-1)*43);
  // Upper bound for the expected number of pairs sharing a cross-edge.
  assert.ok(2n*37n**2n*43n**2n < 57n*6n**2n*50n**2n);
  assert.ok(Math.floor(378/6)-57 >= 5);

  // At 9 <= q/S <= 10 the magnitude in the exponent exceeds 11/20.
  // (40/42)*(4-1/9)/7 + 41/(42*40) = 40*35/(42*9*7)+41/1680.
  assert.ok((40n*35n*1680n + 41n*42n*9n*7n)*20n >
    11n*42n*9n*7n*1680n);
  const x=11n, d=20n;
  const exponentialLowerNumerator=6n*d**3n + 6n*x*d**2n + 3n*x*x*d + x**3n;
  assert.ok(exponentialLowerNumerator*6n*72n*25n**3n >
    6n*d**3n*37n*68n**3n);
  // At q/S >= 10 the balanced-coordinate term alone exceeds 1/2.
  assert.ok(2*40*39 > 42*10*7);
  assert.ok(13n*6n*80n*25n**3n > 8n*37n*68n**3n);

  const slack=k=>1500*(triangle(k-1)+3)-648*(k+1)**2-2;
  assert.equal(slack(41),31426);
  assert.ok(slack(42)>slack(41));
  assert.equal(slack(43)-2*slack(42)+slack(41),204);
  let direct=0, prior=0;
  for(let m=3;m<=100000;m++){
    if(parameters1500(m).prior) prior++;
    else direct++;
  }
  return {lastTarget:100000,direct,prior,pairLossUpper:57,minimumQ:378,
    examples:[811,892,1064,10000,100000].map(parameters1500)};
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href)
  console.log(JSON.stringify(verify1500(),null,2));
