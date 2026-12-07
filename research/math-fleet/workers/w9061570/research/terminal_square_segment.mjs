export function terminalSquareSegment(low, high) {
  if (!Number.isSafeInteger(low) || !Number.isSafeInteger(high) || low < 2 ||
      high < low || high > 10000000000 || high - low > 5000000) throw Error("invalid finite interval");
  const sqrt = n => {
    if (n < 2n) return n;
    let r = 1n << BigInt(Math.ceil(n.toString(2).length / 2));
    for (;;) { const next = (r+n/r)>>1n; if(next >= r) return r; r=next; }
  };
  function prime(q) {
    if(q<2n) return false;
    if(q%2n===0n) return q===2n;
    for(let d=3n;d*d<=q;d+=2n) if(q%d===0n) return false;
    return true;
  }
  const bounds = Math.floor(Math.sqrt(high)), marked = new Uint8Array(bounds+1), primes=[];
  for(let p=2;p<=bounds;p++) {
    if(marked[p]) continue;
    primes.push(p);
    for(let d=p*p;d<=bounds;d+=p) marked[d]=1;
  }
  const mod=15015, qr=new Uint8Array(mod);
  for(let i=0;i<mod;i++) qr[(i*i)%mod]=1;
  const rows={low,high,admissible_prefixes:0,ordered_size_survivors:0,decimal_widths:0,
    quadratic_residue_survivors:0,discriminant_squares:0,integer_crossings:[],prime_witnesses:[]};
  const pow10=[1n];
  const place = n => {const l=n.toString().length;while(pow10.length<=l)pow10.push(pow10.at(-1)*10n);return pow10[l];};
  for(const residue of [8,12]) {
    const start=low+((residue-low%20+20)%20);
    if(start>high)continue;
    const n=1+Math.floor((high-start)/20), rem=new Float64Array(n), last=new Float64Array(n);
    const codes=new Array(n).fill(0n);
    for(let i=0;i<n;i++)rem[i]=start+20*i;
    function append(i,p,e) {
      const bp=BigInt(p), be=BigInt(e);
      codes[i]=(codes[i]*place(bp)+bp)*place(be)+be;
      last[i]=p;
    }
    for(const p of primes) {
      if(p===5)continue;
      let j=0;
      if(p>2) {
        let k=1;while((k*p+1)%20!==0)k++;
        const inverse=(k*p+1)/20;
        j=((p-start%p)%p)*inverse%p;
      }
      const step=p===2?1:p;
      for(let i=j;i<n;i+=step) {
        let e=0;while(rem[i]%p===0){rem[i]/=p;e++;}
        if(e)append(i,p,e);
      }
    }
    for(let i=0;i<n;i++) {
      if(rem[i]>1)append(i,rem[i],1);
      const F=BigInt(start+20*i),C=codes[i];
      rows.admissible_prefixes++;
      let lower=10n*C/F+1n;
      if(lower<=BigInt(last[i]))lower=BigInt(last[i])+1n;
      const upper=(100n*(C+1n)-1n)/F;
      if(upper<lower)continue;
      rows.ordered_size_survivors++;
      for(let Q=place(lower);Q<=10n*upper;Q*=10n) {
        const small=Q/10n>lower?Q/10n:lower, big=Q-1n<upper?Q-1n:upper;
        if(small>big)continue;
        rows.decimal_widths++;
        const D=25n+F*(10n*C*Q+2n);
        if(!qr[Number(D%BigInt(mod))])continue;
        rows.quadratic_residue_survivors++;
        const h=sqrt(D);if(h*h!==D)continue;
        rows.discriminant_squares++;
        if((h+5n)%F!==0n)continue;
        const q=(h+5n)/F;if(q<small||q>big)continue;
        if(F*q*q!==(C*Q+q)*10n+2n)throw Error("incorrect quadratic root");
        const hit={F:Number(F),C:String(C),q:String(q),value:String(F*q*q),prime:prime(q)};
        rows.integer_crossings.push(hit);if(hit.prime)rows.prime_witnesses.push(hit);
      }
    }
  }
  return rows;
}
