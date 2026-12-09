function progressionSpectrum(primes) {
  const modulus = primes.reduce((a,p) => a*p, 1);
  if (primes[0] !== 2) throw Error("the modulus must include parity");
  const totient = primes.reduce((a,p) => a*(p-1), 1);
  const residues = [];
  let x = 0, y = 1;
  do {
    residues.push(x);
    const next = (x+y) % modulus;
    x=y; y=next;
  } while (x!==0 || y!==1);
  const period = residues.length;
  if (period**2 >= 2**32) throw Error("residue counts exceed the word size");
  const freq = new Uint32Array(modulus);
  for (const a of residues) {
    for (const b of residues) {
      if ((a%2) || (b%2)) freq[(a + (b*b)%modulus)%modulus]++;
    }
  }
  for (const p of primes) {
    const step=modulus/p;
    for (let r=0;r<step;r++) {
      let total=0;
      for (let b=r;b<modulus;b+=step) total+=freq[b];
      for (let b=r;b<modulus;b+=step) freq[b]=total-freq[b];
    }
  }
  const max=[{count:-1},{count:-1}], min=[{count:Infinity},{count:Infinity}];
  let sum=0;
  for (let a=0;a<modulus;a++) {
    const v=freq[a], parity=a%2;
    sum+=v;
    if (v>max[parity].count) max[parity]={count:v,first:a,multiplicity:1};
    else if(v===max[parity].count) max[parity].multiplicity++;
    if (v<min[parity].count) min[parity]={count:v,first:a,multiplicity:1};
    else if(v===min[parity].count) min[parity].multiplicity++;
  }
  const sumExact=BigInt(totient)*8n*BigInt(period)**2n/9n;
  if (!Number.isSafeInteger(sum) || BigInt(sum)!==sumExact) throw Error("global mass identity failed");
  for (const z of [...max,...min]) {
    z.numerator=modulus*z.count;
    z.denominator=2*totient*period**2;
    z.meanOverLog=z.numerator/z.denominator/Math.log((1+Math.sqrt(5))/2)**2;
  }
  return {primes,modulus,totient,period,max,min,exactTotal:sum};
}

const primes = [2,3,5,7,11,13,17,19];
console.log(JSON.stringify(primes.map((_,i) => progressionSpectrum(primes.slice(0,i+1))),null,2));
