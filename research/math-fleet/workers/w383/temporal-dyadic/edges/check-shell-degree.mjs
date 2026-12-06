function audit(n) {
  const mask=(1n<<BigInt(n))-1n;
  const rot=x=>((x<<1n)&mask)|(x>>BigInt(n-1));
  const rows=[1n];
  for(let k=1;k<n;k++) {
    const g=rows[k-1], s=rot(g);
    rows.push(g^s^rot(s));
  }
  const result={period:n,offsets:n,coefficientTests:0,surjectivityChecks:0,intertwinings:0};
  const mod=x=>(x%n+n)%n;
  const direct=(bits,a)=>{
    const z=[];
    for(let t=0;t<n;t++) {
      let v=0;
      for(let u=0;u<n;u++) v^=bits[mod(t+u)]*Number((rows[n-1-u]>>BigInt(mod(t-a)))&1n);
      z.push(v);
    }
    return z;
  };
  const delta=b=>b.map((x,i)=>x^b[(i+1)%n]);
  for(let a=0;a<n;a++) for(let i=0;i<n;i++) {
    const b=Array.from({length:n},(_,s)=>Number((s&i)===i));
    const m=direct(b,a), expected=direct(delta(delta(b)),a-3), first=delta(m);
    if(first.some((x,j)=>x!==expected[j])) throw Error("intertwining");
    result.intertwinings++;
    const coeff=m.slice();
    for(let bit=1;bit<n;bit*=2)for(let h=0;h<n;h++)if(h&bit)coeff[h]^=coeff[h^bit];
    for(let h=0;h<n;h++){
      const top=n-1-i+2*h, lo=mod(i+h+1-a);
      const want=Number(i>=2*h && (top&lo)===lo);
      if(coeff[h]!==want) throw Error("coefficient");
      result.coefficientTests++;
    }
    if(i%2===0){
      if(coeff.lastIndexOf(1)!==i/2)throw Error("diagonal");
      result.surjectivityChecks++;
    }
  }
  return result;
}
const results=[2,4,8,16,32].map(audit);
console.log(JSON.stringify(results,null,2));
