import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {selmer,globalClass,span} from '../five-mark-1-2-53/split-descent.mjs';
import {factorEngine,allModels} from '../origin-catalog/origin-catalog.mjs';
import {makeCurve,heights,constants,arithmeticBounds,minimumHeight,saturate,isogenyChecks} from '../eleven-five-mark-classes/group.mjs';
import {logarithmBounds} from '../eleven-five-mark-classes/logarithms.mjs';
import {searchCharts} from '../eleven-five-mark-classes/charts.mjs';


function removeImpossibleDuplicationPrimes(cfg){
 const roots=[0n,BigInt(cfg.p),BigInt(cfg.q)],removed=[],retained=[];
 function mod(a,p){return(a%p+p)%p}
 function power(a,n,p){let r=1n;a=mod(a,p);while(n){if(n%2n)r=r*a%p;a=a*a%p;n/=2n}return r}
 for(const prime of cfg.primes){
  if(prime===2){retained.push(prime);continue}
  const l=BigInt(prime),residues=roots.map(root=>mod(root,l));
  if(residues[0]===residues[1]&&residues[1]===residues[2]){retained.push(prime);continue}
  let pair=null;
  for(let i=0;i<3;i++)for(let j=i+1;j<3;j++)if(residues[i]===residues[j])pair=[i,j];
  if(!pair){retained.push(prime);continue}
  const third=3-pair[0]-pair[1],difference=mod(roots[pair[0]]-roots[third],l);
  if(power(difference,(l-1n)/2n,l)===l-1n)removed.push({prime,pair,third,difference:String(difference)});
  else retained.push(prime);
 }
 return{removed,retained};
}
function verifyClass(row) {
  const cfg=row.cfg, rank=cfg.gens.length, modelScale=BigInt(row.modelScale);
  const [a,b,c]=cfg.abc.map(BigInt);
  const {roots,gs,gcd,sqrt}=makeCurve(cfg), [,p,q]=roots;
  assert.ok(rank>=3 && rank<=5);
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
  assert.ok(sqrt(q)**2n!==q || sqrt(q-p)**2n!==q-p);
  for(const value of [p*q,q*(q-p)]) assert.notEqual(sqrt(value)**2n,value);

  const gram=heights(cfg).box, bounds=constants(gram);
  assert.deepEqual(gram,row.gram);
  assert.deepEqual(bounds,row.constants);
  const refinement=removeImpossibleDuplicationPrimes(cfg);
  assert.deepEqual(refinement,row.refinement);
  assert.deepEqual(minimumHeight({...cfg,primes:refinement.retained},row.minimum.mu),row.minimum.m);
  const scale=BigInt(bounds.scale), mu=BigInt(row.minimum.mu);
  const bound=BigInt(row.saturation.b), determinant=BigInt(bounds.upperDet);
  const ballConstants={3:[6n,1n],4:[32n,2n],5:[60n,2n]};
  const [denominator,piExponent]=ballConstants[rank],r=BigInt(rank);
  assert.ok(bound*bound*scale**r*314n**(2n*piExponent)*mu**r >
    denominator**2n*8n**r*determinant*100n**(2n*piExponent));
  const saturation=saturate(cfg,row.saturation.b,row.saturation.lmax);
  assert.deepEqual(saturation,row.saturation.sat);
  for(let prime=3;prime<=row.saturation.b;prime+=2) {
    let isPrime=true;
    for(let trial=3;trial*trial<=prime;trial+=2) if(prime%trial===0) isPrime=false;
    if(isPrime) assert.equal(saturation[prime].length,rank);
  }

  assert.ok(q<230000000n);
  assert.ok(9n*484n*q <= 1000000n*49n*(q-p));
  assert.ok(bounds.lambdaNum*1000>=bounds.scale);
  for(const [i,j,lower,upper] of gram) if(i===j) assert.ok(4*upper<=1000000000);
  assert.ok(3n*10n**160n*42n**98n*8n**174n*1000n**7n<10n**502n);
  assert.ok(10n**506n*807n**9n<10n**533n && 10n**533n<10n**700n);
  const {Cplus}=arithmeticBounds(cfg);
  const logarithms=logarithmBounds(cfg,bounds,Cplus);
  assert.deepEqual(logarithms,row.logarithms);
  const scan=searchCharts(cfg,gram,logarithms,Cplus);
  assert.deepEqual(scan,row.scan);
  const charts=allModels(scan,factorEngine());
  assert.deepEqual(charts,row.charts);
  const sourceModel=charts.models.find(model=>model.abc.join(',')===cfg.abc.join(','));
  assert.ok(sourceModel);
  assert.deepEqual(sourceModel.marks.map(mark=>mark[0]).sort((a,b)=>BigInt(a)<BigInt(b)?-1:1),row.known);
  for(const model of charts.models) for(const [x,y] of model.marks) {
    assert.equal(model.abc.reduce((value,a)=>value*(1n+BigInt(a)*BigInt(x)),1n),BigInt(y)**2n);
  }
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
