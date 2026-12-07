// Evaluate the same packing policy on independent, geometrically viable
// residual inventories. Each result includes labels and coordinates for replay.
function screenResiduals(rows, search, iterations, seed) {
  const best=[], summary=[];
  for(let i=0;i<rows.length;i++) {
    const r=rows[i], mask=BigInt("0x"+r.need);
    const labels=Array.from({length:r.n},(_,j)=>j+1).filter(k=>mask&(1n<<BigInt(k-1)));
    const result=search(labels,r.side,iterations,seed+i);
    const gap=r.side*r.side-result.area;
    const datum={n:r.n,need:r.need,side:r.side,gap,placed:result.pieces.length,
      missing:result.missing,score:gap/(r.side*r.side),seed:seed+i};
    summary.push(datum);
    best.push({...datum,genome:result.genome,pieces:result.pieces});
    best.sort((a,b)=>a.score-b.score||a.gap-b.gap);
    if(best.length>12)best.pop();
  }
  return {summary,best};
}
module.exports={screenResiduals};
