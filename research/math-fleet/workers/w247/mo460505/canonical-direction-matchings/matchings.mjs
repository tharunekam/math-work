import assert from 'node:assert/strict';

export const triples = [];
for (let a = 0; a < 6; a++)
  for (let b = a+1; b < 6; b++)
    for (let c = b+1; c < 6; c++) triples.push([a,b,c]);
const complement = triples.map(t => triples.findIndex(u => u.every(x => !t.includes(x))));
const pairProfiles = [];
for (let a = 0; a < 6; a++) for (let b = a+1; b < 6; b++)
  pairProfiles.push([a,b,triples.flatMap((t,i) => t.includes(a) && t.includes(b) ? [i] : [])]);

export function predictedShapes() {
  const shapes = new Map();
  function save(pairs, kind, bit, doubled) {
    const weights = triples.map((_, i) => doubled.has(i) ? 2 : doubled.has(complement[i]) ? 0 : 1);
    const signature = weights.join('');
    assert(!shapes.has(signature));
    const exceptional = [];
    for (const [a,b,ids] of pairProfiles) {
      const profile = ids.map(i=>weights[i]).sort().join('');
      if (profile === '0112') continue;
      assert.equal(profile, kind === 'parity' ? '1111' : '0022');
      exceptional.push([a,b]);
    }
    assert.deepEqual(exceptional,pairs);
    shapes.set(signature,{pairs,kind,bit});
  }
  function match(remaining,pairs) {
    if (remaining.length) {
      const [a,...tail]=remaining;
      for (const b of tail) match(tail.filter(x=>x!==b),pairs.concat([[a,b]]));
      return;
    }
    for (let bit=0;bit<2;bit++) {
      const parity=new Set(),cyclic=new Set();
      triples.forEach((t,i)=>{
        const hits=pairs.map(p=>p.filter(x=>t.includes(x)).length);
        if(hits.every(s=>s===1) && pairs.reduce((s,p)=>s^Number(t.includes(p[1])),0)===bit) parity.add(i);
        const j=hits.indexOf(2);
        if(j>=0 && hits[(j+1+bit)%3]===1) cyclic.add(i);
      });
      save(pairs,'parity',bit,parity);
      save(pairs,'cyclic',bit,cyclic);
    }
  }
  match([0,1,2,3,4,5],[]);
  return shapes;
}

export function balancedCount(shapes) {
  const representatives=triples.map((_,i)=>i).filter(i=>i<complement[i]),histogram={};
  for(let serial=0;serial<3**10;serial++) {
    let v=serial;
    const weights=Array(20);
    for(const i of representatives) {
      weights[i]=v%3;
      weights[complement[i]]=2-weights[i];
      v=Math.floor(v/3);
    }
    if(!pairProfiles.every(([a,b,p])=>p.reduce((s,i)=>s+weights[i],0)===4)) continue;
    const h=weights.filter(x=>x===2).length;
    histogram[h]=(histogram[h]||0)+1;
    assert.equal(shapes.has(weights.join('')),h===4||h===6);
  }
  return histogram;
}
