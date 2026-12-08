'use strict';
const assert=require('node:assert/strict');
const crypto=require('node:crypto');
const {primeAlgebra}=require('./prime-polynomial.js');
const {filterTraces}=require('./trace-screens.js');

function blob(value){
  const raw=Buffer.from(JSON.stringify(value)+'\n');
  return crypto.createHash('sha1').update('blob '+raw.length+'\0').update(raw).digest('hex');
}
function verify(model,files){
  const threshold=[10,6][model], trace=h=>h.join(',');
  const {orbits,factors,generic,mixed,staticScreens,adaptive,qualified,terminal,vertical}=files;
  assert.equal(orbits.orbits.length,[288,593][model]);
  const allIds=orbits.orbits.flatMap(q=>q[1]).sort((a,b)=>a-b);
  assert.deepEqual(allIds,factors.factors.map((_,i)=>i));
  assert.equal(mixed.length,orbits.orbits.length);
  const all=new Map(), pure=new Map(generic.map(v=>[v.component,v]));
  const addH=h=>all.set(trace(h),h.map(String));
  for(const z of generic){
    if(z.vertical){assert.equal(model,1);assert(z.support.every(h=>vertical.some(w=>trace(w.firstTrace)===trace(h))));}
    else assert.equal(z.uncoveredSubsets.length,0);
    z.support.forEach(addH);
  }
  for(const [i,z] of mixed.entries()){
    assert.equal(z.index,i);assert.equal(z.blob,blob(z.row));
    assert.equal(z.row.i,orbits.orbits[i][0]);
    if(!z.row.vertical && factors.factors[z.row.i].ids.length>=threshold)assert(pure.has(z.row.i));
    z.row.support.forEach(addH);
  }
  const primes=staticScreens.flat();assert.equal(primes.length,14);
  const remaining=filterTraces([...all.values()],primes,primeAlgebra);
  const later=adaptive.flat().flatMap(d=>d.witnesses).map(w=>({prime:w.p,rows:[w.grade]}));
  const reduced=filterTraces(remaining.real,later,primeAlgebra);
  const q=new Map(qualified.flat().map(v=>[trace(v.h),v]));
  const checked=new Map(),totals={signedPairs:0,intervalExclusions:0,exactBindings:0,exactFields:0,fullPalette:0,sevenPalette:0};
  for(const z of terminal.flat()){
    const r=z.result;assert.equal(z.blob,blob(r));assert.equal(r.model,model);
    const t=trace(r.h);assert(q.has(t));assert(!checked.has(t));assert.equal(r.unresolved,0);
    if(r.saturated){
      const s=r.saturated;assert.equal(s.closed,true);assert.equal(trace(s.h),t);
      assert(s.grades.length);assert(s.grades.at(-1).groups.every(g=>g.possible===false));
      totals.saturatedFields=(totals.saturatedFields||0)+1;
    }else if(r.covered){
      assert.equal(model,1);assert.equal(r.covered,'vertical-complete.json');
      const w=vertical.find(v=>trace(v.firstTrace)===t);assert(w);assert.equal(w.signedBindings,w.inadmissibleHosts+w.intervalExclusions+w.exactTailBindings);
      assert(w.fullPaletteMaxima.every(n=>n<17));totals.signedPairs+=w.signedBindings;totals.intervalExclusions+=w.intervalExclusions;
      totals.exactBindings+=w.exactTailBindings;totals.exactFields+=w.terminalFields;totals.fullPalette+=w.fullPaletteMaxima.length;
    }else{
      assert.equal(t,trace(r.fiber.h));assert.equal(t,trace(r.interval.first));assert.equal(r.interval.model,model);
      assert.equal(r.interval.pairs,r.interval.badHost+r.interval.closed+r.interval.tails.length);
      assert.equal(r.interval.tails.length,r.exact.length);
      totals.signedPairs+=r.interval.pairs;totals.intervalExclusions+=r.interval.closed;totals.exactBindings+=r.exact.length;
      for(const [i,e] of r.exact.entries()){
        const t=r.interval.tails[i];assert.deepEqual(e.binding,[t.i,t.j,t.l,t.s]);assert(e.pieces.length);
        for(const f of e.pieces){assert.equal(f.unresolved,0);totals.exactFields++;
          assert(f.fixedPaletteGrades.every(o=>o.maximumIncludingPins<17));totals.fullPalette+=f.fixedPaletteGrades.length;
          assert((f.sevenPaletteGrades||[]).every(o=>o.maximumIncludingPins<17));totals.sevenPalette+=(f.sevenPaletteGrades||[]).length;
        }
      }
    }
    checked.set(t,true);
  }
  const missing=reduced.real.filter(h=>!checked.has(trace(h)));
  return {model,componentOrbits:mixed.length,pureRows:generic.length,firstTraceFactors:all.size,afterStatic:remaining.real.length,
    afterAdaptive:reduced.real.length,terminalReceipts:checked.size,...totals,unresolvedTraceCount:missing.length,unresolvedTraces:missing};
}
module.exports={verify};
if(require.main===module){
  const fs=require('node:fs'),path=require('node:path');
  const manifest=JSON.parse(fs.readFileSync(process.argv[2]));
  const read=f=>JSON.parse(fs.readFileSync(path.join(__dirname,f)));
  const names=['mixed','staticScreens','adaptive','qualified','terminal'];
  const files=Object.fromEntries(Object.entries(manifest.files).map(([k,v])=>[k,names.includes(k)?v.map(read):read(v)]));
  files.mixed=files.mixed.flat();
  const r=verify(manifest.model,files);console.log(JSON.stringify(r,null,2));
  if(!process.argv.includes('--partial'))assert.equal(r.unresolvedTraceCount,0);
}
