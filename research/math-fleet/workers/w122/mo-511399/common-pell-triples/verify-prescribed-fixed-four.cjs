"use strict";

function checkPrescribedHeights() {
  const mod = (a, m) => (a % m + m) % m;
  function gcd(a, b) {
    while (b) [a, b] = [b, a % b];
    return a < 0n ? -a : a;
  }
  function inverse(a, m) {
    if (m === 1n) return 0n;
    let x = mod(a, m), y = m, r = 1n, s = 0n;
    while (y) {
      const q = x / y;
      [x, y] = [y, x - q * y];
      [r, s] = [s, r - q * s];
    }
    if (x !== 1n) throw Error("nonunit inverse");
    return mod(r, m);
  }
  function crt(a, n, b, m) {
    return mod(a + n * mod((b - a) * inverse(n,m),m), n*m);
  }
  function matrixPower(M, j, m) {
    function multiply(a, b) {
      return [mod(a[0]*b[0]+a[1]*b[2],m),mod(a[0]*b[1]+a[1]*b[3],m),
              mod(a[2]*b[0]+a[3]*b[2],m),mod(a[2]*b[1]+a[3]*b[3],m)];
    }
    let value = [1n,0n,0n,1n];
    while (j) {
      if (j%2n) value = multiply(value,M);
      M = multiply(M,M);
      j /= 2n;
    }
    return value;
  }
  const summary = {coprime_six:{parameters:0,indices:0},
    multiples_of_nine:{parameters:0,indices:0},examples:[]};
  for (let m=1n;m<=100n;m+=2n) {
    if (m%3n===0n && m%9n!==0n) continue;
    const d = m%3n ? 1n : 3n, h=m/d, alpha=m/(d*d), eta=3n/d;
    const t=m+(m+eta)/2n-alpha, z=1n+m*t;
    const B=z+h*h*z*z, T=1n+2n*h*h*z;
    const stats = d===1n ? summary.coprime_six : summary.multiples_of_nine;
    for (let k=1n;k<=4n;k++) {
      const r=1n+4n*m*m*k, g=d*r, A=4n*alpha*B, L=r*r*B-1n, E=L/m;
      const a=g*A, b=g*E, N=2n*r*r*B-1n, D=a+b;
      if (b<=a || gcd(A,E)!==1n || gcd(m,E)!==1n || m*E!==L || (2n*E-eta)%m
          || a*b+1n!==N*N || 1n+m*A!==T*T || g*a!==2n*m*(N+1n)) throw Error("parameters");
      const jE=mod((-a-2n+2n*T)*inverse(2n*a,E),E);
      let mCoprime=m, threePower=1n, jThree=0n;
      while (mCoprime%3n===0n) {
        const next=3n*threePower;
        const lifts=[jThree,jThree+threePower,jThree+2n*threePower]
          .filter(j=>mod(D*j*(j+1n)+2n*j+1n,next)===0n);
        if (lifts.length!==1) throw Error("nonunique Hensel lift");
        jThree=lifts[0]; threePower=next; mCoprime/=3n;
      }
      const jm=crt(-2n,mCoprime,jThree,threePower);
      const j0=crt(jm,m,jE,E);
      for (let offset=0n;offset<3n;offset++) {
        const j=j0+offset*L, modulus=a*L;
        // Keeping P modulo aL permits the exact division (P²−1)/a modulo L.
        const M=matrixPower([N,a,b,N],j,modulus);
        const P=mod(M[0]+M[1],modulus), Q=mod(M[2]+M[3],modulus);
        if ((P*P-1n)%a) throw Error("affine Pell coordinate");
        const u=(P*P-1n)/a, w=N*u+P*Q, C=a+b+2n*(N+1n)*w;
        if (w%L || gcd(gcd(a,b),C)!==g || mod(D*j*(j+1n)+2n*j+1n,L)) throw Error("regularity");
        stats.indices++;
      }
      stats.parameters++;
      if ([1n,5n,9n,27n].includes(m) && k===1n) {
        const row={m,r,g,A,E,T,N,L,j0};
        summary.examples.push(Object.fromEntries(Object.entries(row).map(([key,value])=>[key,value.toString()])));
      }
    }
  }
  return summary;
}

console.log(JSON.stringify(checkPrescribedHeights(), null, 2));
