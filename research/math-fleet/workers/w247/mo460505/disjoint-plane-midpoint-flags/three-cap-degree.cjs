'use strict';
const assert = require('node:assert/strict');
const {models} = require('./pasch-cone-fillings.cjs');
function localModel(model) {
  const points = Array.from({length:13}, (_,i)=>i), histogram = {}, forms = new Set();
  const masks = model.lines.map(l=>l.reduce((s,x)=>s|(1<<x),0));
  const capCounts=Array(14).fill(0);
  for (let s=0;s<8192;s++) if(masks.every(m=>(s&m)!==m))
    capCounts[points.filter(x=>s>>x&1).length]++;
  for (const line of model.lines) {
    const pasches=model.pasches.filter(p=>p.includes(line));
    histogram[pasches.length]=(histogram[pasches.length]||0)+1;
    const used=new Set(), classOf=new Map();
    for (const pasch of pasches) {
      const outside=[...new Set(pasch.flat())].filter(x=>!line.includes(x));
      assert.equal(outside.length,3);
      for (const x of outside) {
        assert.ok(!used.has(x)); used.add(x);
        const missing=line.filter(a=>!pasch.some(l=>l.includes(x)&&l.includes(a)));
        assert.equal(missing.length,1);classOf.set(x,line.indexOf(missing[0]));
      }
      assert.deepEqual(outside.map(x=>classOf.get(x)).sort(),[0,1,2]);
    }
    for (const a of line) {
      const ai=line.indexOf(a),counts={TT:0,TV:0,VV:0,otherPair:0};
      for(const pair of model.lines.filter(l=>l!==line&&l.includes(a))) {
        const colors=pair.filter(x=>x!==a).map(x=>classOf.has(x)?classOf.get(x):3);
        if(colors.every(c=>c===ai))counts.TT++;
        else if(colors.includes(ai)&&colors.includes(3))counts.TV++;
        else if(colors.every(c=>c===3))counts.VV++;
        else {assert.ok(colors.every(c=>c!==ai&&c!==3)&&colors[0]!==colors[1]);counts.otherPair++;}
      }
      assert.equal(counts.otherPair,pasches.length);
      forms.add([pasches.length,counts.TT,counts.TV,counts.VV].join(','));
    }
  }
  assert.equal(capCounts.slice(7).reduce((s,n)=>s+n),0);
  return {linePasches:histogram,types:[...forms].sort(),maximumCap:capCounts.findLastIndex(n=>n>0)};
}
function lawfulProfiles(d) {
  const s=d+1, c=66-s, maximumZeros=Math.floor((52-s)/4), results=[];
  for(let n1=0;n1<=143;n1++) for(let n2=0;n1+n2<=143;n2++) {
    const n4=(s*(s-1)-2*n2-2*(13*s-n1-2*n2))/4;
    const n3=(13*s-n1-2*n2-4*n4)/3,n0=143-n1-n2-n3-n4;
    const counts=[n0,n1,n2,n3,n4];
    if(!counts.every(n=>Number.isInteger(n)&&n>=0))continue;
    if(counts.some((n,k)=>k>0&&n>0&&4-k>40-s))continue;
    const compulsoryExcess=maximumZeros*(2*d-65)-(maximumZeros*c-6*n0);
    results.push({counts,compulsoryExcess});
  }
  return results.sort((a,b)=>a.counts[0]-b.counts[0]);
}
const local=models.map(localModel);
const degrees=[37,38,39].map(d=>({d,profiles:lawfulProfiles(d)}));
assert.deepEqual(degrees.map(q=>q.profiles.map(p=>p.compulsoryExcess)),[[3,9,15,21],[30],[39]]);
assert.ok(lawfulProfiles(36).filter(x=>x.compulsoryExcess<=0).every(x=>x.counts[0]<=11));
console.log(JSON.stringify({local,degrees},null,2));
