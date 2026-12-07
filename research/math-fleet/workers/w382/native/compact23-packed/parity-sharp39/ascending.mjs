/** Enumerate exact continuations in increasing physical position order. */
export function ascendingOpposites(words,target) {
  const results=[];
  for(const w of words){
    const left=BigInt(w),rows=[];
    for(let a=0;a<90;a++)for(let d=1;a+3*d<90;d++){
      const seq=[a,a+d,a+2*d,a+3*d];
      if(seq.some(i=>i<45&&!(left>>BigInt(i)&1n)))continue;
      const tail=seq.filter(i=>i>=45).map(i=>i-45);
      if(!tail.length)throw Error('illegal left half');rows.push(tail);
    }
    const dead=new Set(rows.filter(r=>r.length===1).map(r=>r[0])),available=Array.from({length:45},(_,i)=>i).filter(j=>!dead.has(j));
    const n=available.length,idx=new Map(available.map((x,j)=>[x,j]));
    // Keep the full physical domain in two ordinary 32-bit limbs.
    const clauses=Array.from({length:n},()=>[]);
    for(const r of rows)if(!r.some(j=>dead.has(j))){
      const a=r.map(x=>idx.get(x)),last=a.pop();let lo=0,hi=0;
      for(const j of a)if(j<30)lo|=1<<j;else hi|=1<<(j-30);
      clauses[last].push([lo,hi]);
    }
    const answers=[];let nodes=0;
    function visit(start,k,lo,hi){
      nodes++;
      if(!k){let s=0n;for(let i=0;i<available.length;i++)if(i<30?lo&(1<<i):hi&(1<<(i-30)))s|=1n<<BigInt(available[i]);answers.push(s.toString());return;}
      for(let p=start;p<=n-k;p++){
        if(clauses[p].some(([a,b])=>(a&lo)===a&&(b&hi)===b))continue;
        if(p<30)visit(p+1,k-1,lo|(1<<p),hi);else visit(p+1,k-1,lo,hi|(1<<(p-30)));
      }
    }
    visit(0,target,0,0);answers.sort((a,b)=>BigInt(a)<BigInt(b)?-1:1);
    results.push({word:w,nodes,answers});
  }
  return results;
}
