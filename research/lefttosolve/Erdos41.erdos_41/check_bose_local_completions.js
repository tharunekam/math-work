/* Run beside verify_bose_four_difference_fibres.js with Node. */
const {fieldChart} = require('./verify_bose_four_difference_fibres');
function assert(condition, message) { if (!condition) throw Error(message); }
function audit(q, seed) {
  const {logs,period} = fieldChart(q,3);
  const residue = x=>(x%period+period)%period;
  let state=seed>>>0;
  function bit() {
    state = (Math.imul(1664525,state)+1013904223)>>>0;
    return state>>>31;
  }
  const donor=logs.map(b=>b+period*bit()), chart=new Set(logs);
  const physicalSize=2*period, tripleSet=new Set(), modularTriples=new Set();
  for(let a=0;a<q;a++) for(let b=a;b<q;b++) for(let c=b;c<q;c++){
    const sum=donor[a]+donor[b]+donor[c];
    assert(!modularTriples.has(residue(sum)),'modular B3');
    modularTriples.add(residue(sum)); tripleSet.add(sum);
  }
  // The greedy packing stores two disjoint 32-bit site masks per possible target.
  assert(q<=64,'two masks suffice');
  const usedLo=new Uint32Array(physicalSize),usedHi=new Uint32Array(physicalSize);
  const packed=new Uint8Array(physicalSize), raw=new Uint16Array(physicalSize);
  let signedPatterns=0;
  const lo=donor.map((_,i)=>i<32?1<<i:0),hi=donor.map((_,i)=>i>=32?1<<(i-32):0);
  for(let a=0;a<q;a++) for(let b=a+1;b<q;b++) for(let c=b+1;c<q;c++)
    for(let d=c+1;d<q;d++) for(let e=d+1;e<q;e++){
      const ids=[a,b,c,d,e],sum=donor[a]+donor[b]+donor[c]+donor[d]+donor[e];
      const maskLo=lo[a]|lo[b]|lo[c]|lo[d]|lo[e], maskHi=hi[a]|hi[b]|hi[c]|hi[d]|hi[e];
      for(let i=0;i<5;i++) for(let j=i+1;j<5;j++){
        signedPatterns++;
        const x=sum-2*(donor[ids[i]]+donor[ids[j]]);
        if(x<0||x>=physicalSize) continue;
        assert(!chart.has(x%period),'proper witness at native residue');
        raw[x]++;
        if((usedLo[x]&maskLo)||(usedHi[x]&maskHi)) continue;
        usedLo[x]|=maskLo; usedHi[x]|=maskHi; packed[x]++;
      }
    }
  let minRaw=Infinity,minPacking=Infinity,missing=0;
  const histogram={};
  for(let x=0;x<physicalSize;x++) {
    if(chart.has(x%period)) continue;
    minRaw=Math.min(minRaw,raw[x]);minPacking=Math.min(minPacking,packed[x]);
    histogram[packed[x]]=(histogram[packed[x]]||0)+1;
    if(!packed[x]) missing++;
  }
  // Check every allowed second lift by ordinary triple enumeration, including repetitions.
  let duplicateCompletions=0, twoDuplicateConflicts=0;
  for(let i=0;i<q;i++){
    const other=donor[i]+(donor[i]<period?period:-period);
    const extended=[...donor,other],seen=new Set();
    for(let a=0;a<extended.length;a++) for(let b=a;b<extended.length;b++) for(let c=b;c<extended.length;c++){
      const s=extended[a]+extended[b]+extended[c];assert(!seen.has(s),'allowed extension');seen.add(s);
    }
    duplicateCompletions++;
    for(let j=i+1;j<q;j++){
      assert(logs[i]+period+logs[j]===logs[i]+(logs[j]+period),'two doubled classes');
      twoDuplicateConflicts++;
    }
  }
  return {q,seed,period,physicalSize,distinctTripleSums:tripleSet.size,signedPatterns,
          exteriorTargets:physicalSize-2*q,missingTargets:missing,minProperWitnesses:minRaw,
          minDisjointWitnesses:minPacking,packingHistogram:histogram,
          duplicateCompletions,twoDuplicateConflicts};
}
const records=[[31,4141],[43,7253],[59,11027]].map(([q,seed])=>audit(q,seed));
console.log(JSON.stringify(records,null,2));
