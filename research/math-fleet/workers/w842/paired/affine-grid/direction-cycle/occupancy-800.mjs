import assert from "node:assert/strict";
import {pathToFileURL} from "node:url";

// Each of q labels has f slots. Validate the two-variable coefficient
// identity by comparing all slot subsets with the product polynomial.
function occupiedSlotAudit(q,f) {
  const slots=q*f, stride=q+1;
  const direct=new Uint32Array((slots+1)*stride);
  for (let mask=0; mask<2**slots; mask++) {
    let count=0, labels=0;
    for (let label=0; label<q; label++) {
      let present=false;
      for (let copy=0; copy<f; copy++) {
        if ((mask & (1<<(label*f+copy)))===0) continue;
        count++;
        present=true;
      }
      labels+=Number(present);
    }
    direct[count*stride+labels]++;
  }
  const choose=[1];
  for (let j=1; j<=f; j++) choose.push(choose[j-1]*(f+1-j)/j);
  let coefficients=new Uint32Array(direct.length);
  coefficients[0]=1;
  for (let label=0; label<q; label++) {
    const next=coefficients.slice();
    for (let count=0; count<=label*f; count++) {
      for (let used=0; used<=label; used++) {
        for (let extra=1; extra<=f; extra++) {
          next[(count+extra)*stride+used+1]+=coefficients[count*stride+used]*choose[extra];
        }
      }
    }
    coefficients=next;
  }
  assert.deepEqual(Array.from(coefficients),Array.from(direct));
  return {q,f,subsets:2**slots};
}

export function verifyOccupancyBound() {
  const A_num=4n**7n-3n**7n, A_den=3n**7n;
  // t=7, d=37/6, R=501/1000, x=1/3, e>27/10.
  const B_num=16n*A_num**2n*37n*501n**3n*10n*81n*7000n**4n;
  const B_den=A_den**2n*6n*1000n**3n*27n*48499n**4n*7n;
  assert.ok(50n*B_num<49n*B_den);
  assert.ok(7*81<6**4*7**3);
  assert.ok(270000n*41n**2n<2n**40n);
  assert.ok(42**2<2*41**2);
  const slack=k=>800*((k-1)*(k-2)/2+3)-392*(k+1)**2-2;
  assert.equal(slack(4095),126030526);
  assert.equal(slack(4096)-slack(4095),63544);
  assert.equal(slack(4097)-2*slack(4096)+slack(4095),16);
  assert.ok(Math.floor((7*4096)/6)-57>=5);
  return {minimumS:4096,minimumTargetForFarBand:4094*4093/2+1,
    maximumBillionths:Number((10n**9n*B_num+B_den-1n)/B_den),
    slackAt4095:slack(4095),slotAudits:[[2,2],[2,3],[3,2],[3,3]].map(([q,f])=>occupiedSlotAudit(q,f))};
}

if (process.argv[1] && import.meta.url===pathToFileURL(process.argv[1]).href) {
  console.log(JSON.stringify(verifyOccupancyBound(),null,2));
}
