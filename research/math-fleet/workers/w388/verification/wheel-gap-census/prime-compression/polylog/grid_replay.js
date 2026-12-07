function repro() {
  let checked=0, biggestWidth=0, biggestExponent=0;
  for (const A of [0n,1n,2n,5n,10n,20n]) {
    const D=4n*(A+1n);
    for (const width of [100,257,1024,4096,8192]) {
      const p=1n<<BigInt(width);
      for (const k of [p-1n,p,p+1n,p+7n*p/13n,2n*p-1n]) {
        const n=BigInt(k.toString(2).length), t=n**D;
        if(n<100n||n<D) throw Error("bad numerical setup");
        let r=0n, near=1n;
        while (near<k) { near*=t;r++; }
        const z=near*t**6n, digits=BigInt(z.toString(2).length);
        if (!(k<=near&&near<=k*t&&r<=n&&8n*(r+6n)<t&&digits<=n**4n)) throw Error("grid lemma");
        if (!(z*digits**A<=near*t**7n&&near*t**7n+1n<=k*n**(8n*D+1n))) throw Error("upper transport");
        checked++;
        biggestWidth=Math.max(biggestWidth,Number(n));biggestExponent=Math.max(biggestExponent,Number(r));
      }
    }
  }
  return {checked,largest_input_bits:biggestWidth,largest_grid_exponent:biggestExponent,
    cases:"A=0,1,2,5,10,20; k near powers of two through 8192; full integer arithmetic"};
}
console.log(JSON.stringify(repro(),null,2));
