import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {genericCover} from '../../sadowski-special-fibers/verify_generic_norm_cover.mjs';
import {congruenceLines} from '../../projective-grids/balanced-pell-orbits.mjs';
import {cycle,filterCycle} from './modular-norm-cycles.mjs';

const json = file => JSON.parse(readFileSync(new URL(file,import.meta.url)));
const expected=json('./six-complete.json'), plan=json('./627-cycle-plan.json');
const cycles=json('./627-complete-cycles.json');
const isPrime = p => Number.isInteger(p) && p>=2 && !Array.from({length:Math.floor(Math.sqrt(p))-1},(_,i)=>i+2).some(i=>p%i===0);
const big=expected.find(model=>model.abc[1]===627);
const tasks=new Map(plan.map(r=>[r.squarefree.join(','),r]));
const forced=new Set(big.classes.filter(r=>r.method==='forced-prime').map(r=>r.squarefree.join(',')));

function localProof(row) {
  const key=row.ds.join(',');
  if(forced.has(key)){
    const p=2447,x=722,ds=row.ds.map(BigInt),P=BigInt(p),X=BigInt(x);
    assert.ok(isPrime(p));
    assert.equal(ds[1]%P,0n);
    assert.ok(627%p!==0 && (1+627*x)%p===0);
    assert.ok(ds[0]%P!==0n);
    const residue=(ds[0]*(1n+X))%P;
    for(let y=0n;y<P;y++)assert.notEqual(y*y%P,residue);
    return {method:'forced-prime',prime:p,residue:x};
  }
  if(!tasks.has(key))return;
  const spec=tasks.get(key),receipts=cycles[String(spec.index)];
  assert.equal(row.D[0],spec.D);
  assert.deepEqual(congruenceLines(BigInt(spec.D),626n).map(line=>line.map(Number)),spec.lines.map(l=>[l.m,l.z]));
  assert.equal(receipts.length,spec.lines.length);
  for(const [j,line] of spec.lines.entries()){
    assert.ok(line.primes.every(isPrime));
    const result=cycle(spec.D,line.m,line.z,626,line.primes);
    const filters=filterCycle(result,{abc:row.X,squarefree:row.ds},line.primes,720720);
    assert.deepEqual({cycle:result,filters},receipts[j]);
    assert.ok(filters.every(f=>f.remaining===0));
  }
  return {method:'modular-cycle',classIndex:spec.index};
}
for(const model of expected){
  const abc=model.abc;
  const result=genericCover(abc,abc[1]===627?localProof:undefined);
  assert.deepEqual(result,model);
  assert.equal(result.marks.length,4);
  for(const [sx,sy] of result.marks){
    const x=BigInt(sx),y=BigInt(sy);
    assert.ok(x>0n && y>0n && y*y===abc.reduce((v,a)=>v*(1n+BigInt(a)*x),1n));
  }
  console.log(abc.join(','),'all positive inputs',result.marks.map(r=>r[0]).join(','));
}
