import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {selmer,globalClass,span} from '../five-mark-1-2-53/split-descent.mjs';
import {factorEngine,allModels} from '../origin-catalog/origin-catalog.mjs';
import {makeCurve,heights,constants,arithmeticBounds,minimumHeight,saturate,isogenyChecks} from '../eleven-five-mark-classes/group.mjs';
import {logarithmBounds} from '../eleven-five-mark-classes/logarithms.mjs';
import {searchCharts} from '../eleven-five-mark-classes/charts.mjs';

function verifyClass(row) {
  const cfg=row.cfg, rank=cfg.gens.length, modelScale=BigInt(row.modelScale);
  const [a,b,c]=cfg.abc.map(BigInt);
  const {roots,gs,gcd,sqrt}=makeCurve(cfg), [,p,q]=roots;
  assert.equal(rank,4);
  assert.ok(0n<a && a<b && b<c);
  assert.equal(gcd(gcd(a,b),c),1n);
  assert.equal(p*modelScale**2n,c*(b-a));
  assert.equal(q*modelScale**2n,b*(c-a));
  for(const prime of cfg.primes) {
    assert.ok(Number.isInteger(prime) && prime>=2);
    for(let trial=2;trial*trial<=prime;trial++) assert.ok(prime%trial!==0);
  }
  for(const gap of [2n*p,q,q-p]) {
    let remaining=gap;
    for(const prime of cfg.primes.map(BigInt)) while(remaining%prime===0n) remaining/=prime;
    assert.equal(remaining,1n);
  }
  for(const [n,y,d] of gs) {
    assert.ok(d>0n);
    assert.equal(gcd(n,d),1n);
    assert.equal(y*y,roots.reduce((value,root)=>value*(n-root*d*d),1n));
  }
  const local=selmer(cfg);
  assert.deepEqual(local,row.selmer);
  assert.equal(local.rankBound,rank);
  const labels=[-1n,...cfg.primes.map(BigInt)];
  const kummer=[...roots.slice(0,2).map(root=>[root,0n,1n]),...gs]
    .map(([n,y,d])=>globalClass(n,d,roots,labels));
  assert.deepEqual(kummer,row.kummer);
  assert.equal(span(kummer).size,2**(rank+2));
  const isogeny=isogenyChecks(cfg);
  assert.deepEqual(isogeny,row.isogeny);
  assert.equal(Object.values(isogeny.torsionCounts).reduce((g,n)=>gcd(g,BigInt(n)),0n),4n);
  assert.notEqual(sqrt(q)**2n,q);
  for(const value of [p*q,q*(q-p)]) assert.notEqual(sqrt(value)**2n,value);

  const gram=heights(cfg).box, bounds=constants(gram);
  assert.deepEqual(gram,row.gram);
  assert.deepEqual(bounds,row.constants);
  assert.deepEqual(minimumHeight(cfg,row.minimum.mu),row.minimum.m);
  const scale=BigInt(bounds.scale), mu=BigInt(row.minimum.mu);
  const bound=BigInt(row.saturation.b), determinant=BigInt(bounds.upperDet);
  assert.ok(bound*bound*scale**4n*314n**4n*mu**4n >
    2048n**2n*determinant*100n**4n);
  const saturation=saturate(cfg,row.saturation.b,row.saturation.lmax);
  assert.deepEqual(saturation,row.saturation.sat);
  for(let prime=3;prime<=row.saturation.b;prime+=2) {
    let isPrime=true;
    for(let trial=3;trial*trial<=prime;trial+=2) if(prime%trial===0) isPrime=false;
    if(isPrime) assert.equal(saturation[prime].length,rank);
  }

  assert.ok(q<230000000n);
  assert.ok(9n*484n*q < 1600n*49n*(q-p));
  for(const [i,j,lower,upper] of gram) if(i===j) assert.ok(4*upper<35000000);
  const {Cplus}=arithmeticBounds(cfg);
  const logarithms=logarithmBounds(cfg,bounds,Cplus);
  assert.deepEqual(logarithms,row.logarithms);
  const scan=searchCharts(cfg,gram,logarithms,Cplus);
  assert.deepEqual(scan,row.scan);
  const charts=allModels(scan,factorEngine());
  assert.deepEqual(charts,row.charts);
  return {
    abc:cfg.abc,
    rank,
    coefficientBound:logarithms.coefficientBound,
    exactWords:scan.exactWords,
    eligibleCoordinates:scan.eligible.length,
    divisors:charts.divisors,
    primitiveModels:charts.models.length,
    positiveInputs:charts.models.reduce((total,model)=>total+model.marks.length,0),
    maximum:Math.max(...charts.models.map(model=>model.marks.length))
  };
}

const packet=JSON.parse(readFileSync(new URL('certificates.json',import.meta.url),'utf8'));
const invariants=new Set();
for(const row of packet.rows) {
  const p=BigInt(row.cfg.p),q=BigInt(row.cfg.q);
  const numerator=256n*(p*p-p*q+q*q)**3n,denominator=(p*q*(q-p))**2n;
  const common=makeCurve(row.cfg).gcd(numerator,denominator);
  invariants.add(String(numerator/common)+'/'+String(denominator/common));
}
assert.equal(invariants.size,packet.rows.length);
for(const row of packet.rows) console.log(JSON.stringify(verifyClass(row)));
