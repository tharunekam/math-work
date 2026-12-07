/** Alternating-row/column conservation for a square filled by even-area rectangles.
 * A mixed-parity box contributes (+/- its even side) to just one coordinate.
 * For a future freely rotatable mixed box, the signs of X+Y and X-Y are independent. */
function rectangleStripeGate(side,boxes){
  if(side%2!==0||boxes.some(([,w,h])=>(w*h)%2!==0))return null;
  const ids=new Map(boxes.map(([id],i)=>[id,i])),weights=boxes.map(([,w,h])=>w%2?h/2:h%2?w/2:0);
  let mixed=0,total=0;
  for(let i=0;i<weights.length;i++)if(weights[i]){mixed|=1<<i;total+=weights[i];}
  const origin=1n<<BigInt(total),memo=new Map([[0,origin]]),shift=weights.map(BigInt);
  function sums(m){
    if(memo.has(m))return memo.get(m);const bit=m&-m,j=31-Math.clz32(bit),v=sums(m^bit);
    const r=(v<<shift[j])|(v>>shift[j]);if(memo.size<50000)memo.set(m,r);return r;
  }
  return (remaining,trace)=>{
    let xMask=0,knownY=0;
    for(const [id,y,w,h]of trace){
      if(w%2)xMask|=1<<ids.get(id);
      if(h%2)knownY+=(y%2?-1:1)*(w/2);
    }
    const free=sums(remaining&mixed),delta=BigInt(Math.abs(knownY));
    return {possible:Boolean(sums(xMask)&(free<<delta)&(free>>delta)),xMask,knownY};
  };
}
export {rectangleStripeGate};
