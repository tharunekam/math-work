// Compare the published sparse mapping against the physically reconstructed sorted source.
export function readImplications(source,raw){
  const n=source.length,flags=new Uint8Array(n),distances=[n,0,0,0,0,0];
  let at=0,prior=0,links=0;
  function nat(){let w=0,p=1;for(;;){if(at===raw.length)throw Error('truncated implication');
    const b=raw[at++];w+=(b&127)*p;if(b<128){if(p>1&&!b)throw Error('noncanonical integer');return w;}
    p*=128;if(!Number.isSafeInteger(p))throw Error('oversized integer');}}
  function pop(w){let n=0;while(w){w&=w-1n;n++;}return n;}
  while(at<raw.length){
    const gap=nat(),back=nat(),i=prior+gap,j=i-back;
    if(gap<=0||back<=0||i>=n||j<0||flags[j])throw Error('invalid implication ordinal');
    const seed=BigInt(source[i]),smaller=BigInt(source[j]);
    if(smaller>=seed||(smaller&seed)!==smaller)throw Error('invalid physical subset');
    const weight=pop(seed^smaller);if(weight<1||weight>=distances.length)throw Error('invalid weight difference');
    flags[i]=1;distances[0]--;distances[weight]++;links++;prior=i;
  }
  if(n!==2355942||links!==334012)throw Error('unexpected covering family size');
  return {source:n,links,minima:n-links,distances};
}
