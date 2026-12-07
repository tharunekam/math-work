function examples() {
  const sizes = [64, 256, 1024, 4096, 16384, 32768];
  const rows = [];
  for (const J of sizes) {
    const max = 4*J;
    const prime = new Uint8Array(max+1).fill(1);
    prime[0]=prime[1]=0;
    for(let p=2;p*p<=max;p++) if(prime[p]) {
      for(let n=p*p;n<=max;n+=p) prime[n]=0;
    }
    const u=2*J;
    let q=u+1;
    while(!prime[q]) q++;
    const old=[];
    for(let p=2;p<=u;p++) if(prime[p]) old.push([p,p<=J? (p-(q*J)%p)%p:0]);
    let live=0, actualRemainders=0;
    for(let i=1;i<=J;i++) {
      const n=q*i;
      let survives=true;
      for(const [p,a] of old) {
        actualRemainders++;
        if(n%p===a) {survives=false;break;}
      }
      if(survives!==Boolean(prime[J+i])) throw Error('prime/row mismatch at '+J+','+i);
      if(survives) live++;
    }
    rows.push({J,u,q,H:q*J,old_rows:old.length,band_primes_and_survivors:live,
      actual_integer_remainder_comparisons:actualRemainders});
  }
  return rows;
}
console.log(JSON.stringify(examples(),null,2));
