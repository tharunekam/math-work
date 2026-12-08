// Run with Node.js: node replay.mjs
// BigInt arithmetic, exhaustive trial-division prime tests, floor square roots.
function gcd(a, b) {
  while (b !== 0n) [a, b] = [b, a % b];
  return a;
}
function prime(n) {
  if (n < 2n) return false;
  for (let p = 2n; p*p <= n; p++) if (n%p === 0n) return false;
  return true;
}
function nextPrime(n) {
  do { n++; } while (!prime(n));
  return n;
}
function root(n, k) {
  if (n < 0n) throw Error("negative radicand");
  let lo = 0n, hi = 1n;
  while (hi**k <= n) hi *= 2n;
  while (hi-lo > 1n) {
    const mid = (hi+lo)/2n;
    if (mid**k <= n) lo = mid;
    else hi = mid;
  }
  return lo;
}
const abs = n => n < 0n ? -n : n;
const max = (a,b) => a > b ? a : b;

// P=2h with h odd, so 4 never divides d|P. Every integral center C=aP/d
// satisfies |4dC-dP|=P|4a-d| >= P. The furthest possible exact strip
// from such a center is d*(floor(sqrt(ceil(y/d)^3))+1).
function separated(P, x, b, y, divisors) {
  const endpoint = max(abs(4n*b-P),abs(4n*(b+y)-P));
  for (const [d, bound] of divisors) {
    if (P <= d*endpoint + 4n*d*bound) return false;
    if (4n*d*x <= y && P <= d*endpoint + 4n*d*(y+1n)) return false;
  }
  return true;
}
function verify() {
  const stats = { tested: 0, eligible: 0, primeGap: 0, plus: 0, minus: 0,
    firstHalfLarge: 0, separateAllIntegralStrips: 0, separateSubquadratic: 0,
    separateCoprimeLeftEndpoint: 0 };
  let plusExample = null, minusExample = null;
  for (const x of [7n,11n,13n,17n,19n,23n,29n,31n,37n,41n,43n]) {
    let P = 1n;
    for (let p=2n; p<=x; p++) if (prime(p)) P *= p;
    const h=P/2n, plus=h%4n===1n;
    if (2n*h!==P || h%2n!==1n) throw Error("half-period");
    for (const y of [root(x**3n,2n),root(x**9n,5n),x*x,2n*x*x,4n*x*x]) {
      const divisors=[];
      for (let d=1n; d<=y; d++) if (P%d===0n) {
        const ceil=(y+d-1n)/d;
        divisors.push([d,d*(root(ceil**3n,2n)+1n)]);
      }
      for (let s=x; s<=6n*x; s++) for (const r of [-1n,0n,1n,s/2n]) {
        const b=(plus ? (h+s*s)/2n : (h-s*s)/2n-y)+r;
        if (b<0n || (plus ? h>2n*b : 2n*(b+y)>=h)) continue;
        stats.tested++;
        const t=root(plus ? 2n*b-h : h-2n*(b+y)-1n,2n);
        const u=root(plus ? 2n*(b+y)-h : h-2n*b-1n,2n);
        if (t<x || t*t>(u-t)**3n) continue;
        stats.eligible++;
        const q=nextPrime(t);
        if ((q-t)**3n>t*t) continue;
        stats.primeGap++;
        const square=q*q, n=(plus ? h+square : h-square)/2n, m=n-b;
        if (q>u || square%4n!==1n || n%2n!==1n || m<1n || m>y ||
            (plus ? 2n*n!==h+square : 2n*n+square!==h) || gcd(n,P)!==1n) {
          throw Error("square site or corridor");
        }
        if (plus) stats.plus++; else stats.minus++;
        if (2n*b+y>=P || b**10n<=y**19n) continue;
        stats.firstHalfLarge++;
        if (!separated(P,x,b,y,divisors)) continue;
        stats.separateAllIntegralStrips++;
        if (y>=x*x) continue;
        stats.separateSubquadratic++;
        if (gcd(b,P)!==1n) continue;
        stats.separateCoprimeLeftEndpoint++;
        const row={x,P,h,b,y,t,u,q,n,m};
        if (plus && !plusExample) plusExample=row;
        if (!plus && !minusExample) minusExample=row;
      }
    }
  }
  return {stats,plusExample,minusExample};
}
console.log(JSON.stringify(verify(),(_,v)=>typeof v==="bigint" ? v.toString():v,2));
