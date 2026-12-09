function refineProgression(initial, initialCount, chooseLarge, primes) {
  const base=9699690, basePhi=1658880, period=5040;
  const marked=new Uint8Array(base); marked.fill(1);
  for(const p of [2,3,5,7,11,13,17,19]) for(let j=0;j<base;j+=p) marked[j]=0;
  function sequence(mod) {
    const linear=new Uint32Array(period), square=new Uint32Array(period);
    let x=0,y=1;
    for(let i=0;i<period;i++) {
      linear[i]=x; square[i]=x*x%mod;
      const next=(x+y)%mod; x=y; y=next;
    }
    if(x!==0 || y!==1) throw Error("not a period modulo "+mod);
    return [linear,square];
  }
  const [a,b]=sequence(base);
  const indices=new Uint32Array(initialCount);
  let count=0;
  for(let s=0;s<period;s++)for(let t=0;t<period;t++){
    if(s%3===0&&t%3===0) continue;
    const shift=(a[s]+b[t])%base;
    if(marked[(initial+base-shift)%base]){if(count>=indices.length)throw Error("too many initial pairs");indices[count++]=s*period+t;}
  }
  if(count!==initialCount)throw Error("wrong starting count");
  let mod=BigInt(base), residue=BigInt(initial), phi=BigInt(basePhi);
  const chain=[];
  for(const p of primes) {
    const [A,B]=sequence(p), hist=new Uint32Array(p);
    function cost(id) {
      const s=Math.floor(id/period), t=id-s*period;
      const u=A[s]+B[t]; return u>=p?u-p:u;
    }
    for(let j=0;j<count;j++) hist[cost(indices[j])]++;
    let best=0;
    for(let r=1;r<p;r++) if(chooseLarge? hist[r]<hist[best]:hist[r]>hist[best]) best=r;
    const old=count; count=0;
    for(let j=0;j<old;j++){const id=indices[j];if(cost(id)!==best)indices[count++]=id;}
    if(count!==old-hist[best])throw Error("incorrect refinement");
    let y=0n,P=BigInt(p);
    while((residue+mod*y)%P!==BigInt(best))y++;
    residue+=mod*y; mod*=P; phi*=P-1n;
    chain.push({p,residueModPrime:best,dropped:old-count,surviving:count});
  }
  const num=mod*BigInt(count), den=2n*phi*BigInt(period)**2n;
  function gcd(a,b){while(b!==0n){const c=a%b;a=b;b=c;}return a;}
  const g=gcd(num,den);
  return {initial,initialCount,chooseLarge,period,modulus:String(mod),residue:String(residue),
    totient:String(phi),surviving:count,numerator:String(num/g),denominator:String(den/g),
    computedMean:Number(num/g)/Number(den/g)/Math.log((1+Math.sqrt(5))/2)**2,chain};
}

const fs = require('node:fs');
const base = JSON.parse(fs.readFileSync(process.argv[2],'utf8')).at(-1);
const extras = [23,29,31,41,61,71,83,107,167,181,211,241,281,421,503,541,631,911,1009,1427];
const rows = [...base.max.map(r=>[true,r]),...base.min.map(r=>[false,r])];
console.log(JSON.stringify(rows.map(([large,r])=>refineProgression(r.first,r.count,large,extras)),null,2));
