/** Enumerate high-suffix covers for a finite family of arbitrary raw boards
 * and all integral paired lifts of the supplied primitive domino boards.
 * Older raw boards may be supplied implicitly up to the lower cutoff.
 */
export function mixedHighSuffix(primitive,rawMasks,low=126) {
  const raw=rawMasks.map(hex=>BigInt("0x"+hex));
  const length=m=>m.toString(2).length;
  const ceiling=Math.max(low,...raw.map(length));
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
  for(let n=low+1;n<=limit;n++){
    if(n*(n+1)*(n+2)/3%4)continue;
    const goal=((1n<<BigInt(n))-1n)^lower;
    const opts=[...choices[n%2]].filter(row=>row[1]<=n).map(row=>row[0]);
    let union=0n;for(const m of opts)union|=m;
    if((union&goal)!==goal)continue;
    individual.push(n);
    const cols=[];for(let j=low+1;j<=n;j++){const bit=1n<<BigInt(j-1);cols.push([bit,opts.filter(m=>m&bit)]);}
    cols.sort((a,b)=>a[1].length-b[1].length);
    let winners=new Set();
    function visit(used){
      nodes++;let need=goal&~used;
      if(!need){winners.add(used);return;}
      let best=null;
      for(const [bit,rows]of cols)if(bit&need){
        const usable=rows.filter(m=>!(m&used));if(!usable.length)return;
        if(!best||usable.length<best.length)best=usable;if(best.length===1)break;
      }
      for(const m of best)visit(used|m);
    }
    visit(0n);
    if(winners.size){actual.push([n,[...winners].map(m=>m.toString(16))]);population.push([n,winners.size]);}
  }
  return {low,ceiling,templates:templates.length,primeMax,exception,limit,
    highBoards:choices.map(c=>c.size),nodes,individual,population,actual};
}
