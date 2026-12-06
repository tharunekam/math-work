import assert from "node:assert/strict";
import {pathToFileURL} from "node:url";

export function isPrime(n) {
  if (!Number.isSafeInteger(n) || n<2) return false;
  for (let d=2; d*d<=n; d++) if (n%d===0) return false;
  return true;
}

// The labels are slopes modulo q, together with the vertical direction q.
function auditPlane(q) {
  assert.ok(isPrime(q));
  const order=q*q;
  const directions=Array.from({length:order},()=>new Uint8Array(order));
  for (let i=0; i<order; i++) {
    for (let j=i+1; j<order; j++) {
      const dx=(j%q-i%q+q)%q;
      const dy=(Math.floor(j/q)-Math.floor(i/q)+q)%q;
      let slope=q;
      if (dx!==0) {
        slope=0;
        while ((slope*dx)%q!==dy) slope++;
        assert.ok(slope<q);
      }
      directions[i][j]=slope;
    }
  }
  const points=[];
  let subsets=0;
  function extend(first,mask) {
    if (points.length===q+1) {
      assert.equal(mask,(1<<(q+1))-1);
      subsets++;
      return;
    }
    const need=q+1-points.length;
    for (let point=first; point<=order-need; point++) {
      let nextMask=mask;
      for (const prior of points) nextMask|=1<<directions[prior][point];
      points.push(point);
      extend(point+1,nextMask);
      points.pop();
    }
  }
  extend(0,0);
  return {q,pointSets:subsets};
}

export function verifyFieldConstruction() {
  const width=24576;
  const anchors=[1511,1523,1531,1543,1549];
  const maxAnchor=anchors.at(-1), q=38068249;
  const minimum=maxAnchor*(q+width)+2;
  assert.ok(anchors.every(isPrime) && isPrime(q));
  assert.ok(q>=maxAnchor*width && q*q>2**42);
  assert.equal(minimum,59005785927);
  assert.ok(anchors.reduce((p,a)=>p*BigInt(a),1n)>1500n*2n**42n);
  const anchorsChecked=anchors.map(a=>{
    const margin=(a-1500)*minimum-a*(a*width+1);
    assert.ok(margin>0 && minimum-1-a*width>a*q);
    return {a,margin};
  });
  const smallPlanes=[2,3,5].map(auditPlane);
  assert.deepEqual(smallPlanes.map(p=>p.pointSets),[4,126,177100]);
  return {width,q,fieldPoints:q*q,minimum,anchorsChecked,smallPlanes};
}

if (process.argv[1] && import.meta.url===pathToFileURL(process.argv[1]).href) {
  console.log(JSON.stringify(verifyFieldConstruction(),null,2));
}
