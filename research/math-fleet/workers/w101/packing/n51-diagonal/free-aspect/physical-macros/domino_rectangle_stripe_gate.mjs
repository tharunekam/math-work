// Half-cell stripe charges for tiles k by 2k in an integral rectangle.
// Even k contributes zero. For odd k the contribution is plus or minus k
// on exactly one axis. The two signed sums X+Y and X-Y of an unstarted
// piece can be chosen independently. Started odd-width pieces have a shared
// unknown X sign; a started even-width piece has a known Y sign from its row.
export function dominoRectStripeGate(width,height,labels) {
  if((width*height)%2)throw Error("A domino board has even area");
  const targetX=width%2 ? height/2 : 0, targetY=height%2 ? width/2 : 0;
  const odd=labels.filter(k=>k%2), offset=odd.reduce((total,k)=>total+k,0),unit=1n<<BigInt(offset);
  const oddIndex=new Map(odd.map((k,i)=>[k,1n<<BigInt(i)]));
  const weights=new Map(odd.map((k,i)=>[1n<<BigInt(i),BigInt(k)])),cache=new Map([[0n,unit]]);
  function charges(bits) {
    if(cache.has(bits))return cache.get(bits);
    const b=bits&-bits,prior=charges(bits^b),w=weights.get(b),v=(prior<<w)|(prior>>w);
    if(cache.size>=60000){cache.clear();cache.set(0n,unit);}
    cache.set(bits,v);return v;
  }
  const oddMask=(1n<<BigInt(odd.length))-1n;
  const shift=(v,d)=>d<0 ? v>>BigInt(-d) : v<<BigInt(d);
  return (_remaining,_line,trace)=>{
    let left=oddMask,fixedX=0n,fixedY=0;
    for(const [k,y,w] of trace){if(!(k%2))continue;const b=oddIndex.get(k);left^=b;
      if(w%2)fixedX|=b;else fixedY+=(y%2?-1:1)*k;}
    const free=charges(left), x=charges(fixedX);
    return !!(x & shift(free,targetX+targetY-fixedY) & shift(free,targetX-targetY+fixedY));
  };
}
