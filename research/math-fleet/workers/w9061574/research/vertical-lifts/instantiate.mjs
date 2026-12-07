import { readFileSync } from 'node:fs';

function instantiate(L, classes, data, previous) {
  function check(b, detail) { if (!b) throw new Error(detail); }
  function mod(a,n) { return (a%n+n)%n; }
  function inverse(a,m) {
    let b=m, u=1n, v=0n;
    while (b) {
      const q=a/b;
      [a,b]=[b,a%b];
      [u,v]=[v,u-q*v];
    }
    check(a===1n, "translation is not invertible");
    return mod(u,m);
  }
  function pow(x,n,m) {
    let r=1n;
    for (x%=m;n;n/=2n) {
      if (n%2n) r=r*x%m;
      x=x*x%m;
    }
    return r;
  }
  check(L>=0n, "negative vertical exponent");
  const P=BigInt(data.verticalPeriod), Q=BigInt(data.rootModulus), Z=Q/6n;
  const t=7n*mod((49n-L)*inverse(7n,P),P);
  check(t%7n===0n && mod(L+t-49n,P)===0n,"inconsistent shift");
  const y=mod(pow(6n,t/7n,Z)*BigInt(data.baseRoot),Z);
  let root=y+Z*mod((1n-y)*inverse(Z%6n,6n),6n);
  const M=BigInt(previous.modulus), H=BigInt(data.oldPrimeToSix);
  const largest=BigInt(data.maxDivisor)>M?BigInt(data.maxDivisor):M;
  if (root<=largest) root+=Q*(1n+(largest-root)/Q);
  check(root%6n===1n && root>largest, "invalid proper-divisor bound");
  check(root%H===(BigInt(previous.seed)%H)*pow(6n,t/7n,H)%H,
    "translated old seed mismatch");
  // On the selected vertical the residues are k = a-t (mod e).
  // Translating every residue of a cover preserves total coverage.
  for (const [,a,e,ds] of classes) {
    const d=BigInt(ds), b=mod(BigInt(a)-t,BigInt(e));
    check((pow(root,7n,d)*pow(3n,L,d)*pow(2n,b,d)+1n)%d===0n,
      "translated row failed at divisor "+ds);
  }
  return {vertical:L.toString(),degree:7,root:root.toString(),
    rootProgressionModulus:Q.toString(), shift:t.toString(),
    translatedRowsChecked:classes.length};
}

const [input,...extra]=process.argv.slice(2);
if (input===undefined || extra.length || !/^\d+$/.test(input)) {
  throw new Error('usage: node instantiate.mjs NONNEGATIVE_INTEGER');
}
const read = path => JSON.parse(readFileSync(new URL(path,import.meta.url),'utf8'));
console.log(JSON.stringify(instantiate(BigInt(input),read('./compact-classes.json'),
  read('./compact-parameters.json'),read('../fifth-cover/c4-verified.json')),null,2));
