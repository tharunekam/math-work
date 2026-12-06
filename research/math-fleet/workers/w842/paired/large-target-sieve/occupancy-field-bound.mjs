import assert from "node:assert/strict";
import {pathToFileURL} from "node:url";
import {alignedBound,checkWindow} from "./aligned-wheel.mjs";
import {isPrime} from "./field-directions.mjs";
import {verifyOccupancyBound} from "../affine-grid/direction-cycle/occupancy-800.mjs";

export function verifyGlobalBound() {
  const far=verifyOccupancyBound();
  const anchors=[809,811,821,823,827];
  const small=[2,3,5,7,11,13,17], width=9216;
  const maxAnchor=anchors.at(-1), q=7621633;
  const minimum=maxAnchor*(q+width)+2, previousMinimum=32188945707;
  const wheel=alignedBound(width,maxAnchor,small);
  assert.deepEqual([wheel.period,wheel.otherPrimes,wheel.minimum,wheel.maximum,wheel.worstStart],
    [510510,136,8,52,241610]);
  const direct=[0,2412,5712,123456,241610,510509].map(s=>checkWindow(s,width,maxAnchor,small));
  assert.deepEqual(direct.slice(0,5).map(r=>r.lower),[32,19,30,23,8]);
  assert.ok(anchors.every(isPrime) && isPrime(q));
  assert.equal(minimum,6310712125);
  assert.ok(minimum>=far.minimumTargetForFarBand);
  assert.ok(q>=maxAnchor*width && q*q>previousMinimum);
  const primeProduct=anchors.reduce((p,a)=>p*BigInt(a),1n);
  assert.ok(primeProduct>800n*BigInt(previousMinimum));
  const margins=anchors.map(a=>(a-800)*minimum-a*(a*width+1));
  assert.ok(margins.every(x=>Number.isSafeInteger(x) && x>0));
  return {minimum,previousMinimum,farMinimum:far.minimumTargetForFarBand,width,q,anchors,
    primeProduct:String(primeProduct),margins,wheel,direct};
}

if (process.argv[1] && import.meta.url===pathToFileURL(process.argv[1]).href) {
  console.log(JSON.stringify(verifyGlobalBound(),null,2));
}
