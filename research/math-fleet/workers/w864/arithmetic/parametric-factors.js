'use strict';

// For two factors (1+a*d)(1+b*d) = 1+k^4 with gcd(a,b)=1.
// Enumerate all candidates with the reduced fourth-root denominator X <= 2^bits.
function fourthRoot(n) {
  if (n < 2n) return n;
  let x = 1n << BigInt(Math.ceil(n.toString(2).length / 4));
  for (;;) {
    const next = (3n*x + n/(x*x*x))/4n;
    if (next >= x) return x;
    x = next;
  }
}
function smallGcd(a,b) { while (b) [a,b] = [b,a%b]; return a; }
function splits(c) {
  const primes = [];
  let rest=c;
  for (let p=2;p*p<=rest;++p) {
    if (rest%p) continue;
    primes.push(BigInt(p));
    while (rest%p===0) rest/=p;
  }
  if (rest>1) primes.push(BigInt(rest));
  let possibilities=[[1n,1n,1n]];
  // For R fourth-free with prime support in c, S complements R so R*S = rad(R)^4.
  for (const p of primes) {
    const extra=[];
    for (const [r,s,v] of possibilities) for(let j=1;j<=3;++j)
      extra.push([r*p**BigInt(j),s*p**BigInt(4-j),v*p]);
    possibilities=possibilities.concat(extra);
  }
  return possibilities;
}
function searchPair(a,b,bits,rows,stats) {
  const c=a+b, ab=BigInt(a*b), cap=1n<<BigInt(bits), scale=8n*cap*cap;
  for (const [r,s,v] of splits(c)) {
    for(let g=1;g**4<=c;++g) {
      if(c%(g**4)) continue;
      const C=BigInt(c/g**4), G=BigInt(g);
      ++stats.equations;
      function test(X,Y) {
        if (s*Y**4n-ab*r*X**4n!==C) return;
        const k=v*G*G*X*Y, d=r*(G*X)**4n;
        const p=1n+BigInt(a)*d, q=1n+BigInt(b)*d;
        if (p*q!==k**4n+1n) throw Error('factorization mismatch');
        rows.push([a,b,d.toString(),k.toString(),p.toString(),q.toString()]);
      }
      for(let x=1;x*x<Number(C) && BigInt(x)<=cap;++x) {
        const X=BigInt(x), num=ab*r*X**4n+C;
        if (num%s===0n) {
          const Y=fourthRoot(num/s);
          if (smallGcd(X,Y)===1n) test(X,Y);
        }
      }
      // floor(scale * fourth_root(ab*r/s)), obtained without floating point.
      let u=fourthRoot(ab*r*scale**4n/s), w=scale;
      let yPrev=1n,yOlder=0n,xPrev=0n,xOlder=1n;
      while(w!==0n) {
        const digit=u/w, X=digit*xPrev+xOlder, Y=digit*yPrev+yOlder;
        if (X>cap) break;
        ++stats.convergents;
        if (X*X>=C) test(X,Y);
        [xOlder,xPrev]=[xPrev,X]; [yOlder,yPrev]=[yPrev,Y];
        [u,w]=[w,u%w];
      }
    }
  }
}
function scan(maxB,bits,minB=2) {
  const candidates=[], stats={equations:0,convergents:0,pairs:0};
  for(let b=minB;b<=maxB;++b) for(let a=1;a<b;++a) if(smallGcd(a,b)===1) {
    ++stats.pairs;
    searchPair(a,b,bits,candidates,stats);
  }
  return {maxB,bits,minB,stats,candidates};
}

function power(base, exponent, modulus) {
  let r=1n;
  while (exponent>0n) {
    if (exponent%2n) r=r*base%modulus;
    base=base*base%modulus;
    exponent/=2n;
  }
  return r;
}
function pellChecks(bound) {
  let c=1n,s=1n,passesP=0,passesQ=0;
  const hits=[];
  for(let j=1;j<=bound;++j) {
    [s,c]=[3n*s+4n*c,2n*s+3n*c];
    const k=2n*c*s, e=k**4n, P=1n+8n*c**3n*(c-1n), Q=1n+8n*c**3n*(c+1n);
    if(s*s!==2n*c*c-1n || P*Q!==e+1n) throw Error('Pell identity failed');
    const one=power(3n,e,P)===1n, two=power(3n,e,Q)===1n;
    if(one) ++passesP;
    if(two) ++passesQ;
    if(one && two && power(3n,e,e+1n)===1n) hits.push([j,k.toString()]);
  }
  return {bound,passesP,passesQ,hits};
}
function smallCrossCheck(all) {
  const brute=[];
  for(let a=1;a<200;++a) for(let b=a+1;b<=200;++b) {
    if(smallGcd(a,b)!==1) continue;
    for(let d=1;d<=2500;++d) {
      const value=d*(a*b*d+a+b), k=Math.round(Math.sqrt(Math.sqrt(value)));
      // value and k^4 are exact JS integers in this independent small box.
      if(k**4===value) brute.push([a,b,d,k].join(':'));
    }
  }
  const recovered=all.filter(r=>BigInt(r[2])<=2500n).map(r=>r.slice(0,4).join(':'));
  if(JSON.stringify(brute.sort())!==JSON.stringify(recovered.sort())) throw Error('Cross-check failed');
  return brute.length;
}
if(require.main===module) {
  const data=scan(200,200);
  console.log(JSON.stringify(data));
  console.log(JSON.stringify({smallCrossCheck:smallCrossCheck(data.candidates),pell:pellChecks(175)}));
}
