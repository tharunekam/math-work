(() => {
  const U=3475355n, V=3473408n;
  const bits=21n, scale=2n**bits;
  const lowN=U*(scale-1n), lowD=V*scale;
  function isPrime(q) {
    if(q<2n) return false;
    for(let d=2n;d*d<=q;d++) if(q%d===0n) return false;
    return true;
  }
  const roots=[],hits=[];
  let states=0,maximumDepth=0;
  for(let p=3n;p*(lowN-lowD)<=lowN+lowD;p+=2n) {
    if(!isPrime(p) || (p+1n)*V>=p*U) continue;
    roots.push(String(p));
    // S lies between p-(p+1)/L (included) and p-(p+1)/T (excluded).
    const l=p*lowN-(p+1n)*lowD, h=p*U-(p+1n)*V;
    const stack=[[p,0n,1n,1]];
    while(stack.length) {
      const [q,n,d,depth]=stack.pop();states++;
      maximumDepth=Math.max(maximumDepth,depth);
      if(n*U>=h*d) continue;
      if(n*lowN>=l*d) {hits.push([p,q]);continue;}
      // Inserting the next binary one k places away yields S'=(2^k*n+1)/(2^k*d).
      // All its later bits together contribute at most one further unit in that denominator.
      for(let z=2n;;z*=2n) {
        const nextN=z*n+1n, nextD=z*d;
        if((nextN+1n)*lowN<l*nextD) break;
        if(nextN*U<h*nextD && isPrime(z*q-1n))
          stack.push([z*q-1n,nextN,nextD,depth+1]);
      }
    }
  }
  if(hits.length) throw Error("admissible dyadic prefix");
  const out={bits:Number(bits),possiblePrimeRoots:roots.length,states,maximumDepth,hits:[]};
  if(typeof process!=="undefined") process.stdout.write(JSON.stringify(out,null,2)+"\n");
  return out;
})()
