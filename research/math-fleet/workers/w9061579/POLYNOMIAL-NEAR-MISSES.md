# Distance to the nearest triangle on polynomial index families

For a triangular input T(n) let Δ(n)=min_j |D(T(n))−T(j)|. For fixed P∈Q[X], [W125's effective stabilization](https://github.com/tharunekam/math-work/blob/7a4d101173e61cdce0f4cb9c6813b743913f86b4/research/math-fleet/workers/w125/polynomial/EFFECTIVE_RIGIDITY.md) gives a polynomial H(10^k)=D(T(P(10^k))) on each of finitely many eventual progressions of natural indices. Split k=2t+r and put x=10^t, F(x)=8H(10^r x²)+1. Constant H is immediate. Otherwise F has degree 2e>0 and positive rational leading coefficient f.

**Theorem.** If f is nonsquare then Δ(P(10^k))=x^(e+o(1))=H(10^k)^(1/2+o(1)). If f is a rational square, the gap Δ itself is eventually a computable rational polynomial of degree at most e on every progression of a finite additional refinement. In particular every nonconstant positive-leading integer polynomial P, and every fixed rational polynomial P with terminating positive leading coefficient, satisfies Δ(P(10^k))=P(10^k)^(1+o(1)) on its nonnegative integral values. The last implication uses W125's nonsquare leading coefficient for a discriminant of degree twice the degree of P.

**Proof.** Successively compare the coefficients of degrees 2e through e in U² and F. This gives the polynomial part U of the Laurent expansion √F=U+O(1/x). If f is nonsquare, U has irrational leading coefficient. Fix η>0. For putative approximations |y−U(x)|<x^(−η), take the integer vector (y,x^e,…,x,1). At infinity use y−U(x) and the monomial coordinate forms. At 2 and 5 take all coordinate forms. Each real monomial cancels its two finite-place factors. The full product is at most |y−U(x)|, whereas the norm is comparable to x^e. By [Schlickewei's theorem, Theorem 2.3](https://www.numdam.org/item/AST_2008__317__1_0.pdf), an infinite sequence would satisfy a fixed nonzero rational linear relation along a subsequence. Its coefficient at y cannot vanish since a nonzero polynomial has finitely many roots. Thus y=R(x) with rational R and R−U→0, which would force R=U. Taking η<1 to absorb the Laurent tail gives a lower bound with any prescribed power loss on the distance from √F to odd integers. Multiplication by √F+y gives the value gap. The upper bound follows from odd-square spacing.

For square f all coefficients of U are rational. With Q a common denominator, refine t by the eventual residues of 10^t modulo 2Q. Then U(x) has a fixed residue modulo 2. Every potentially minimizing odd square is (U(x)+b)² for one of finitely many rational offsets |b|≤3: the two odd integers bracketing √F suffice. Comparing the eventual signs and sizes of F−(U+b)² makes their least absolute value a polynomial on this progression. Divide by eight. The irrational-gap threshold is ineffective.

## Quintic with square leading and trailing discriminant coefficients

For P(X)=(44X⁵−5X³+5X−44)/33, the [W125 positive control](https://github.com/tharunekam/math-work/blob/7a4d101173e61cdce0f4cb9c6813b743913f86b4/research/math-fleet/workers/w125/polynomial/secondary-leading/CONSTRUCTIVE_WALKS.md) has leading coefficient 16/9 and constant term 9 in the discriminant. Despite these two exact squares,

    Δ(P(X)) ≍ X⁴,     X=10^k, k→∞.

Here F itself has degree eight in X, so no parity split is necessary. For each of the 22 classes of k, the 2-adic valuations of the square-root polynomial's coefficients in ascending degree are −7,0,−2,∞,2 (∞ denotes a zero coefficient). Thus U(10^k) has valuation −7 for every sufficiently large k. Its denominator is uniformly bounded across the finitely many polynomials, which places it a fixed positive real distance from any integer. Applying √F−U→0 gives the asserted lower bound. Odd-square spacing gives the upper bound.

The following Node program computes all 22 rational coefficient lists using exact interpolation. W125 proved degree eight and stabilization on each class from k=110. Nine samples therefore determine the polynomial. The program independently compares at a tenth sample and checks every displayed valuation. Copy the code block to polynomial-near.js and run `node polynomial-near.js`.

```javascript
"use strict";
function isqrt(n) {
  if (n < 0n) throw new RangeError("negative radicand");
  if (n < 2n) return n;
  let x = 1n << BigInt(Math.ceil(n.toString(2).length / 2));
  for (;;) {
    const next = (x + n / x) / 2n;
    if (next >= x) return x;
    x = next;
  }
}
function triangular(n) { return n * (n + 1n) / 2n; }
function indexOfTriangle(a) {
  const s = 8n * a + 1n;
  const r = isqrt(s);
  return r * r === s ? (r - 1n) / 2n : null;
}
function difference(a) {
  const s = String(a);
  let v = "";
  for (let i = 1; i < s.length; i++) v += Math.abs(s.charCodeAt(i) - s.charCodeAt(i - 1));
  return BigInt(v || "0");
}
function gcd(a,b){if(a<0n)a=-a;if(b<0n)b=-b;while(b){const r=a%b;a=b;b=r;}return a;}
function frac(n,d=1n){if(d===0n)throw Error("zero denominator");if(d<0n){n=-n;d=-d;}let g=gcd(n,d);return [n/g,d/g];}
function add(a,b){return frac(a[0]*b[1]+a[1]*b[0],a[1]*b[1]);}
function neg(a){return [-a[0],a[1]];}
function mul(a,b){return frac(a[0]*b[0],a[1]*b[1]);}
function div(a,b){return frac(a[0]*b[1],a[1]*b[0]);}
function fstr(a){return a[0]+(a[1]===1n?"":"/"+a[1]);}
function evaluate(poly,x){let a=frac(0n);for(let i=poly.length-1;i>=0;i--)a=add(mul(a,frac(x)),poly[i]);return a;}
function qControl(X){const t=44n*X**5n-5n*X**3n+5n*X-44n;if(t%33n)throw Error("nonintegral index");const n=t/33n;return 8n*difference(triangular(n))+1n;}
function interpolateGeom(samples,base,B){
  const deg=samples.length-1,out=[];
  for(let j=0;j<=deg;j++){let a=samples.slice();let den=base**BigInt(j);const bj=B**BigInt(j);for(let l=0;l<=deg;l++)if(l!==j){const b=B**BigInt(l);a=a.slice(1).map((s,i)=>s-b*a[i]);den*=bj-b;}out.push(frac(a[0],den));}return out;
}
function sqrtPart(F){
  const e=(F.length-1)/2, top=F.at(-1), a=isqrt(top[0]),b=isqrt(top[1]);if(a*a!==top[0]||b*b!==top[1])return null;const u=Array.from({length:e+1},()=>frac(0n));u[e]=frac(a,b);
  for(let i=e-1;i>=0;i--){let c=F[e+i];for(let j=i+1;j<e;j++)c=add(c,neg(mul(u[j],u[e+i-j])));u[i]=div(c,mul(frac(2n),u[e]));}return u;
}
function runControl(){
const results=[];const B=10n**22n;
for(let r=0;r<22;r++){const k=110+r,base=10n**BigInt(k), samples=Array.from({length:10},(_,i)=>qControl(base*B**BigInt(i)));const f=interpolateGeom(samples.slice(0,9),base,B);const check=evaluate(f,base*B**9n);if(check[1]!==1n||check[0]!==samples[9])throw Error("interpolation check");
  const u=sqrtPart(f), val=evaluate(u,base);
  const d=val[1], rem=(val[0]%(2n*d)+2n*d)%(2n*d);
  const co=f.map(fstr),su=u.map(fstr);results.push({residue:r,discriminant:co,sqrtPolynomial:su,atBaseResidueMod2:fstr(frac(rem,d))});
}return results;
}
if (require.main === module) {
  const result=runControl();
  for (const row of result) {
    function valuation(s) {
      const [n,d="1"]=s.split("/"); if(n==="0")return null;
      function v(x){let a=BigInt(x),k=0;while(a%2n===0n){a/=2n;k++;}return k;}
      return v(n)-v(d);
    }
    if (JSON.stringify(row.sqrtPolynomial.map(valuation))!==JSON.stringify([-7,0,-2,null,2])) throw Error("Unexpected 2-adic certificate");
  }
  process.stdout.write(JSON.stringify(result,null,2)+"\n");
}

```
