// Run with Node.js; every comparison is exact BigInt arithmetic.
const mod = (a, m) => (a % m + m) % m;
function inverse(a, modulus) {
  let r=mod(a,modulus), s=modulus, u=1n, v=0n;
  while (s) { const q=r/s; [r,s]=[s,r-q*s]; [u,v]=[v,u-q*v]; }
  if (r!==1n) throw Error('nonunit');
  return mod(u,modulus);
}
function check(x) { if (!x) throw Error('character jet identity failed'); }
function value(coeff,t) { return coeff.reduceRight((y,a)=>t*y+a,0n); }
function derivs(coeff,t) {
  return [value(coeff,t),value(coeff.slice(1).map((a,i)=>a*BigInt(i+1)),t),
    value(coeff.slice(2).map((a,i)=>a*BigInt((i+2)*(i+1)/2)),t)];
}
const counters={disks:0,triples:0,additive:0,multiplicative:0,rational:0};
const polynomials=[[1n,1n,1n],[3n,-2n,0n,3n],[1n,1n,2n,0n,5n]];
for (const p of [2n,3n,5n,7n]) {
  for (let k=2;k<=9;k++) {
    const e=Math.ceil(k/3), b=p**BigInt(e), m=p**BigInt(k), hi=m/b, lo=hi/b;
    for (let t=0n;t<(b<6n?b:6n);t++) {
      counters.disks++;
      for (const co of polynomials) {
        const [f,a,c]=derivs(co,t), isUnit=mod(f,p)!==0n;
        const inv=isUnit?inverse(f,m):0n;
        const A=a*inv, B=c*inv;
        const n=hi<7n?hi:7n;
        // Include a sample near the residue precision boundary.
        const xs=[...new Set([...Array(Number(n)).keys()].map(BigInt).concat([hi-1n]))];
        const vals=new Map(xs.map(x=>[x,mod(value(co,t+b*x),m)]));
        const invs=isUnit?new Map(xs.map(x=>[x,inverse(vals.get(x),m)])):null;
        const buckets=new Map();
        for (const x of xs) for (const y of xs) for (const z of xs) {
          const t1=mod(x+y-z,hi),t2=mod((x-z)*(y-z),lo);
          const quadratic=t1*t1-2n*t2;
          const v=mod(vals.get(x)+vals.get(y)-vals.get(z),m);
          check(v===mod(f+b*a*t1+b*b*c*quadratic,m));
          const key=t1+','+t2;
          const product=isUnit?mod(vals.get(x)*vals.get(y)*invs.get(z),m):null;
          if (isUnit) {
            check(product===mod(f*(1n+b*A*t1+b*b*(B*quadratic+A*A*t2)),m));
            // Reciprocal rational evaluation: 1/f has second coefficient A²-B.
            const prodInv=mod(invs.get(x)*invs.get(y)*vals.get(z),m);
            check(prodInv===mod(inv*(1n-b*A*t1+b*b*((A*A-B)*quadratic+A*A*t2)),m));
            counters.multiplicative++; counters.rational++;
          }
          if (buckets.has(key)) {const [old,oldProduct]=buckets.get(key);check(old===v&&oldProduct===product);}
          else buckets.set(key,[v,product]);
          counters.additive++; counters.triples++;
        }
      }
    }
  }
}
console.log(JSON.stringify(counters));
