function run() {
  const terms = (...rows) => new Map(rows.filter(([,v]) => v !== 0n));
  const scalar = x => terms([0,BigInt(x)]);
  function add(a,b,sign=1n) {
    const c = new Map(a);
    for (const [j,v] of b) {
      const w = (c.get(j)||0n)+sign*v;
      if (w===0n) c.delete(j); else c.set(j,w);
    }
    return c;
  }
  function mul(a,b) {
    let c = new Map();
    for (const [j,v] of a) for (const [k,w] of b) c=add(c,terms([j+k,v*w]));
    return c;
  }
  function pow(a,k) {
    let b=scalar(1);
    for(let j=0;j<k;j++) b=mul(b,a);
    return b;
  }
  const equal=(a,b)=>add(a,b,-1n).size===0;
  let checked=0;
  for(const [a,b,c,d] of [[1,2,3,5],[-3,2,1,7],[4,-5,2,-11],[3,1,-2,1]]) {
    const Z=terms([0,BigInt(a)],[1,BigInt(b)],[-1,BigInt(c)]);
    const D=scalar(d),T=[scalar(2),Z],U=[scalar(1),Z];
    const disc=add(pow(Z,2),scalar(4*d),-1n);
    for(let k=2;k<=16;k++) {
      T.push(add(mul(Z,T[k-1]),mul(D,T[k-2]),-1n));
      U.push(add(mul(Z,U[k-1]),mul(D,U[k-2]),-1n));
      const diff=add(pow(T[k],2),mul(disc,pow(U[k-1],2)),-1n);
      if(!equal(diff,mul(scalar(4),pow(D,k)))) throw new Error('Dickson identity');
      if(T[k].get(k)!==BigInt(b)**BigInt(k)) throw new Error('degree');
      if(T[k].get(k-1)!==BigInt(k*a)*BigInt(b)**BigInt(k-1)) throw new Error('upper');
      if(T[k].get(1-k)!==BigInt(k*a)*BigInt(c)**BigInt(k-1)) throw new Error('lower');
      if(U[k-1].get(k-1)!==BigInt(b)**BigInt(k-1)) throw new Error('quotient degree');
      checked++;
    }
  }
  return {integer_laurent_instances:checked,checks_per_instance:5,largest_multiplier:16};
}
process.stdout.write(JSON.stringify(run(),null,2)+'\n');
