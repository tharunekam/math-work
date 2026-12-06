function sqrt(n) {
  if (n < 2n) return n;
  let x = 1n << BigInt((n.toString(2).length + 1) >> 1);
  for (;;) { const y = (x+n/x)/2n; if (y>=x) return x; x=y; }
}
function check(ok,claim) { if (!ok) throw Error(claim); }
function verify() {
  let norms=0, reductions=0, squareValues=0;
  for (let r=1n;r<=10001n;r+=2n) {
    const h=r*r,D=h+1n,E=4n*D-1n;
    const N=16n*r**6n+53n*r**4n+52n*h+16n, K=32n*r**3n+53n*r;
    check(N===D*D+D*E*(4n*D-2n)+E*E,'field norm');
    check(64n*N===K*K+519n*h+1024n,'square gap identity');
    check(r<10n ? sqrt(N)**2n!==N : 64n*N<(K+1n)**2n,'strict gap'); norms++;
    for (const t of [-3n,0n,1n,2n,77n]) {
      const G=D*t+E; check(t*G-4n===(D*t-1n)*(t+4n),'square normalization');
      const W=t; check((4n*W*D+h)*(D-W)*E-h*W*E**2n-4n*D*(D-W)**2n===-D*(4n*W-1n)*(4n*D*W-5n*D+1n),'last factor'); reductions++;
    }
    if (r>51n) continue;
    for (const first of [-1n,1n]) {
      let a=1n,U=first;
      for (let i=0;i<50;i++) {
        const s=U+2n*r*a,Z=2n*a+r*s,t=s*s,Y=s*Z;
        check(Z*Z===D*t+E,'torus parametrization');
        [a,U]=[(2n*h+1n)*a+r*U,4n*D*r*a+(2n*h+1n)*U];
        const H=D*t-1n,J=(t-1n)*(t+3n);
        for (const sign of [-1n,1n]) {
          const x4=(Z+sign*r*s)**2n-4n;
          check((2n*h*Y+sign*2n*r*H)**2n===16n*h*h+4n*h*H*x4,'second factor');
          check(((t-1n)*Z+sign*(t+3n)*r*s)**2n===16n*h+J*x4,'third factor');
          squareValues++;
        }
      }
    }
  }
  return {norms,reductions,squareValues};
}
console.log(JSON.stringify(verify()));
