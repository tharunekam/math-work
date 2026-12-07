export function partitionAudit(input, excludedMasks) {
  const {labels,width:side} = input;
  const n = labels.length;
  if (n > 23) throw Error('Subset census bound');
  const all = (1 << n) - 1;
  const sums = new Int32Array(all+1);
  const areas = labels.map(k => k*(k+1));
  const isSquare = new Int16Array(side*side+1);
  for (let s=2;s<=side;s+=2) isSquare[s*s]=s;
  const buckets = Array.from({length:n},()=>[]);
  for (let m=1;m<all;m++) {
    const last=31-Math.clz32(m), rest=m^(1<<last);
    const s=isSquare[sums[m]=sums[rest]+areas[last]];
    if (!s || labels[last]>=s) continue;
    buckets[31-Math.clz32(m&-m)].push({m,s,last,rest});
  }
  let partitions=0, largestSurvivors=0, oppositeSurvivors=0, unresolved=0;
  const passed = new Map();
  const failedProjection = new Set();
  const selected = [];
  function supportsOpposite({m,s}) {
    if (passed.has(m)) return passed.get(m);
    const groups=new Set();
    let spanning=0;
    for (let j=0;j<n;j++) if ((m&(1<<j)) && labels[j]+1>=s) spanning|=1<<j;
    function group(unused,remaining,selected) {
      if (remaining===0) { groups.add(selected); return; }
      if (!unused) return;
      const bit=unused&-unused, j=31-Math.clz32(bit);
      group(unused^bit,remaining,selected);
      for (let width=labels[j];width<=labels[j]+1 && width<=remaining;width++)
        group(unused^bit,remaining-width,selected|bit);
    }
    group(m,s,0);
    let possible=false;
    for (const a of groups) {
      for (const b of groups) if (!(a&b&~spanning)) {possible=true; break;}
      if (possible) break;
    }
    passed.set(m,possible);
    return possible;
  }
  function measure() {
    partitions++;
    if (selected.some(({s,last,rest}) => rest===0 || labels[last]+labels[31-Math.clz32(rest)]>s)) return;
    largestSurvivors++;
    if (!selected.every(supportsOpposite)) return;
    oppositeSurvivors++;
    for (const {m} of selected) {
      let raw=0n;
      for(let j=0;j<n;j++) if(m&(1<<j)) raw|=1n<<BigInt(labels[j]-1);
      const hex=raw.toString(16);
      if (excludedMasks.has(hex)) { failedProjection.add(hex); return; }
    }
    unresolved++;
  }
  function expand(open) {
    if (open===0) {measure(); return;}
    for (const board of buckets[31-Math.clz32(open&-open)]) if ((board.m&open)===board.m) {
      selected.push(board); expand(open^board.m); selected.pop();
    }
  }
  expand(all);
  return {partitions,largestSurvivors,oppositeSurvivors,unresolved,
    witnessComponents:[...failedProjection].sort()};
}
