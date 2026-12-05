// Direct finite-field check for several varying negative base and high torus exponents.
// Run with Node. All integer multiplications on exponents here are within its exact range.
function gcd(a, b) {
  while (b) [a, b] = [b, a % b];
  return a;
}
function inverseMod(a, n) {
  let u = 1, v = 0, x = a, y = n;
  while (y) {
    const q = Math.floor(x/y);
    [u, v] = [v, u-q*v];
    [x, y] = [y, x%y];
  }
  if (x !== 1) throw Error("nonunit");
  return (u%n+n)%n;
}
function requireThat(b) { if (!b) throw Error("verification failed"); }
function audit(p, poly, t) {
  const q = 2**p, M = q+1, L = M/3, N = q*q-1;
  requireThat(gcd(t,N)===1);
  function mul(x,y) {
    let z=0;
    while (y) { if (y&1) z^=x; y>>=1; x<<=1; if(x&q) x^=poly; }
    return z;
  }
  function prod(x,y) {
    const a=x%q,b=Math.floor(x/q),c=y%q,d=Math.floor(y/q),bd=mul(b,d);
    return (mul(a,c)^bd) + q*(mul(a,d)^mul(b,c)^bd);
  }
  function power(x,e) {
    let z=1;
    while(e) { if(e%2) z=prod(z,x); x=prod(x,x); e=Math.floor(e/2); }
    return z;
  }
  requireThat(power(2,q)===2 && power(2,2)!==2);
  let z=0;
  for(let a=2;a<q;++a) {
    const u=power(a+q,q-1);
    if(power(u,3)!==1 && power(u,L)!==1) { z=power(u,3); break; }
  }
  requireThat(z!==0 && z!==1 && power(z,L)===1);
  for(let k=2;k*k<=L;++k) requireThat(L%k!==0);
  const index=new Map();
  for(let i=1;i<=(L-1)/2;++i) {
    const h=Math.floor(power(z,i)/q);
    requireThat(!index.has(h)); index.set(h,i);
  }
  const slopes=new Map();
  for(const [h,i] of index) {
    const target=power(power(h,t),q-2);
    if(!index.has(target)) continue;
    const j=index.get(target);
    for(const e of [j,L-j]) {
      const residue=(e*inverseMod(i,L))%L;
      const r=residue+L*((((1-residue)*inverseMod(L%3,3))%3+3)%3);
      slopes.set(r,i);
    }
  }
  const r=Math.min(...slopes.keys());
  requireThat(Number.isFinite(r));
  const base=q-1-t;
  const d=base+(q-1)*((((r-base)*inverseMod((q-1)%M,M))%M+M)%M);
  const x=power(1^power(z,slopes.get(r)),N-1);
  const xs=new Set([0,1,q,q^1]);
  let root=x;
  for(let i=0;i<2*p;++i) {
    for(const a of [root,power(root,N-1),power(root^1,N-1)]) {xs.add(a);xs.add(a^1);}
    root=prod(root,root);
  }
  requireThat(xs.size===6*p+4);
  for(const a of xs) requireThat((power(a,d)^power(a^1,d))===1);
  return {p,t,slopes:slopes.size,r,d,x,verifiedInputs:xs.size};
}
for(const t of [5,7,11,13,17]) console.log(JSON.stringify(audit(11,2053,t)));
