/** Enumerate high-suffix covers for a finite family of arbitrary raw boards
 * and all integral paired lifts of the supplied primitive domino boards.
 * Older raw boards may be supplied implicitly up to the lower cutoff.
 */
export function mixedHighSuffix(primitive,rawMasks,low=126) {
  const raw=rawMasks.map(hex=>BigInt("0x"+hex));
  const length=m=>m.toString(2).length;
  const ceiling=raw.reduce((cap, m) => Math.max(cap, length(m)), low);
  const templates=[...new Map(primitive.map(b=>[b.ks.join(","),b])).values()];
  let primeMax=0,exception=0;
  function prime(n){if(n<2)return false;for(let p=2;p*p<=n;p++)if(n%p===0)return false;return true;}
  for(const {ks,max} of templates){
    const ev=ks.filter(k=>k%2===0),od=ks.filter(k=>k%2===1);
    if(!ev.length||!od.length||max<2)throw Error("Unexpected one-parity or singleton template");
    for(const k of ks)if(prime(k))primeMax=Math.max(primeMax,k);
    for(const wrong of [ev.at(-1),od.at(-1)]){
      for(let g=1;g*wrong<=ceiling;g+=2){
        if(g===1&&(ks[0]===1||ks.some((k,i)=>i&&k===ks[i-1]+1)))continue;
        exception=Math.max(exception,g*max);
      }
    }
  }
  const limit=4*Math.max(primeMax,Math.ceil(exception/2),Math.ceil(ceiling/2))+5;
  const choices=[new Map(),new Map()];
  for(const m of raw)if(length(m)>low)for(const c of choices)c.set(m,length(m));
  for(const {ks,max} of templates){
    for(let g=1;g*max<=limit;g++){
      if(g*max<=low)continue;
      if(g===1&&(ks[0]===1||ks.some((k,i)=>i&&k===ks[i-1]+1)))continue;
      const centers=ks.map(k=>g*k);
      const allowed=[0,1].filter(p=>centers.every(c=>c<=ceiling||c%2===p));
      if(!allowed.length)continue;
      const m=centers.reduce((v,c)=>v|(3n<<BigInt(c-2)),0n);
      for(const p of allowed)choices[p].set(m,g*max);
    }
  }
  const lower=(1n<<BigInt(low))-1n,actual=[],population=[],individual=[];let nodes=0;
  // Each column is built once, sorted by the largest label in its square.
  // Its eligible prefix can be found by binary search at any target N.
  for (let parity = 0; parity < 2; parity++) {
    const rows = [...choices[parity]].sort((a,b) => a[1] - b[1]);
    const columns = Array.from({length:limit+1}, () => []);
    for (let i = 0; i < rows.length; i++) {
      let blocks = rows[i][0] >> BigInt(low), offset = low + 1;
      while (blocks) {
        let word = Number(blocks & 4294967295n) >>> 0;
        while (word) {
          const least = word & -word;
          columns[offset + 31 - Math.clz32(least)].push(i);
          word = (word ^ least) >>> 0;
        }
        blocks >>= 32n; offset += 32;
      }
    }
    const ends = new Uint32Array(limit+1);
    for (let n=low+1; n<=limit; n++) {
      if (n%2!==parity || n*(n+1)*(n+2)/3%4) continue;
      const goal=((1n<<BigInt(n))-1n)^lower;
      const order=[];
      for (let j=low+1;j<=n;j++) {
        const ids=columns[j];
        while (ends[j]<ids.length && rows[ids[ends[j]]][1]<=n) ends[j]++;
        if (!ends[j]) break;
        order.push(j);
      }
      if (order.length!==n-low) continue;
      individual.push(n);
      order.sort((a,b)=>ends[a]-ends[b]);
      const candidates=order.map(j=>[1n<<BigInt(j-1),columns[j],ends[j]]);
      const winners=new Set();
      function visit(used) {
        nodes++;
        const need=goal&~used;
        if (!need) {winners.add(used);return;}
        let best=null;
        for (const [bit,ids,end] of candidates) {
          if (!(need&bit)) continue;
          const usable=[];
          for(let i=0;i<end;i++) {
            const mask=rows[ids[i]][0];
            if (!(mask&used)) {
              usable.push(mask);
              if (best && usable.length >= best.length) break;
            }
          }
          if (!usable.length) return;
          if (!best || usable.length < best.length) best=usable;
          if (best.length === 1) break;
        }
        for (const mask of best) visit(used|mask);
      }
      visit(0n);
      if (winners.size) {
        actual.push([n,[...winners].map(m=>m.toString(16))]);
        population.push([n,winners.size]);
      }
    }
  }
  actual.sort((a,b)=>a[0]-b[0]); population.sort((a,b)=>a[0]-b[0]); individual.sort((a,b)=>a-b);
  return {low,ceiling,templates:templates.length,primeMax,exception,limit,
    highBoards:choices.map(c=>c.size),nodes,individual,population,actual};
}
