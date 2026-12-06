/** Prefix minima and the best continuation by an unrestricted final window. */
export function prefixPrices(caps) {
  const prefixes=[new Uint8Array([0])];
  let tails=new Uint8Array([caps[45]]);
  for(let width=1;width<=22;width++){
    const half=2**(width-1),p=new Uint8Array(2*half),t=new Uint8Array(2*half);
    for(let mask=0;mask<t.length;mask++){
      let value=prefixes[width-1][mask&(half-1)]+Number(mask>=half);
      for(let length=2;length<=width;length++){
        const prior=width-length;
        value=Math.min(value,prefixes[prior][mask&((1<<prior)-1)]+caps[length]);
      }
      p[mask]=value;
      t[mask]=Math.min(tails[mask&(half-1)],value+caps[45-width]);
    }
    prefixes.push(p);tails=t;
  }
  return tails;
}

