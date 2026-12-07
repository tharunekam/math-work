"use strict";

function qs(j){let T=j==1?[2,[16,-15],[34,-15],[17,-8]]:[1,[1,-1],[1,-1],[1,-1]], lim=j==1?[404687,11706,149516,4593]:[148206,25834,1274033,1274033], max=Math.max(...lim),bad=new Uint8Array(max+1),out=[[],[],[],[]],M=1e12,mo=(a,p)=>(a%p+p)%p;function pw(a,n,p){let t=1;a=mo(a,p);for(;n;n=Math.floor(n/2)){if(n%2)t=t*a%p;a=a*a%p}return t}for(let p=2;p*p<=max;p++)if(!bad[p])for(let k=p*p;k<=max;k+=p)bad[k]=1;for(let p=7;p<=max;p+=6){if(bad[p])continue;let u=1;for(let a=2;u==1;a++)u=pw(a,(p-1)/3,p);let rr=[u,u*u%p],em=rr.map(a=>[a,a+p*mo(-Math.round((a*a+a+1)/p)*pw(2*a+1,p-2,p),p)]);for(let h=0;h<4;h++){if(p>lim[h])continue;for(let r of rr){let [R,S]=[[1,r],[r,1],[r,r],[r,r*r%p]][h];let sig=null,ok=true;for(let k=0;k<3&&ok;k++){let [a,b,n,g]=[[1,R,721,1],[1,S,35929,1],[R,S,35208,T[0]]][k];for(let [w,w2] of em){let d=T[k+1][0]+T[k+1][1]*w2,v=0,N=n,e=0;while(d%p==0){d/=p;v++}let L=mo(b-w*a,p);if(!L){while(N%p==0){N/=p;e++}L=(N%p)*pw((3*(w*w%p)%p)*(a*a%p)%p,p-2,p)%p}if(v%3!=e%3){ok=false;break}let z=pw((mo(d,p)*g%p)*pw(L,p-2,p),(p-1)/3,p);if(sig===null)sig=z;else if(z!==sig){ok=false;break}}}if(ok){out[h].push(p);break}}}}let q=new Set;function walk(i,x,used){if(i==4){const step=x*(j==2?6:1);for(let f=step;f<=M;f+=step)if(j==2||(f%2&&f%3))q.add(f);return}let min=1;for(let a=i+1;a<4;a++)min*=out[a][0];for(let p of out[i]){if(x*p*min>M)break;if(!used.includes(p))walk(i+1,x*p,[...used,p])}}walk(0,1,[]);return [...q].sort((a,b)=>a-b)}

function auditOuterGap(denominators) {
  const primes = [];
  const sieve = new Uint8Array(1000001);
  for (let p = 2; p < sieve.length; p++) {
    if (sieve[p]) continue;
    primes.push(p);
    if (p <= 1000) for (let j = p*p; j < sieve.length; j += p) sieve[j] = 1;
  }
  function gcd(a,b) { while (b) [a,b] = [b,a%b]; return a; }
  function normalize(a,b) { const g=gcd(a,b); return String(a/g)+"/"+String(b/g); }
  function root(n,k) {
    if (n < 2n) return n;
    let v=BigInt(Math.floor(k===2?Math.sqrt(Number(n)):Math.cbrt(Number(n))));
    if (k===2) v=(v+n/v)/2n;
    else v=(2n*v+n/(v*v))/3n;
    const power=x=>k===2?x*x:x*x*x;
    while (power(v)>n) v--;
    while (power(v+1n)<=n) v++;
    return v;
  }
  let attempted=0, integral=0, square=0, pairs=0, known=0, full=0;
  const novel={};
  const solved=[];
  for (const q of denominators) {
    if (!Number.isSafeInteger(q) || q<1 || q>1e12) throw Error("denominator");
    const Q=BigInt(q), Q3=Q*Q*Q, gap=35929n*Q3, D=721n*Q3;
    const factor = new Map([[19,1],[31,1],[61,1]]);
    let temp=q;
    for (const p of primes) {
      if (p*p>temp) break;
      while (temp%p===0) { factor.set(p,(factor.get(p)||0)+3);temp/=p; }
    }
    if(temp>1) factor.set(temp,(factor.get(temp)||0)+3);
    const ff=[...factor].sort((a,b)=>b[0]-a[0]);
    if(ff.reduce((a,[p,e])=>a*BigInt(p)**BigInt(e),1n)!==gap) throw Error("factorization");
    const limit=root(gap-1n,3);
    const powers=ff.map(([p,e])=>{
      const out=[1n],P=BigInt(p);
      for(let j=0;j<e;j++){const t=out[out.length-1]*P;if(t>limit)break;out.push(t);}
      return out;
    });
    let knownQ=0;
    function check(h) {
      attempted++;
      const rhs=4n*(gap/h)-h*h;
      if(rhs%3n) return;
      integral++;
      const t=rhs/3n, r=root(t,2);
      if(r*r!==t) return;
      square++;
      if(r<=h || (r-h)%2n) return;
      const x=(r-h)/2n,z=x+h;
      if(z*z*z-x*x*x!==gap)throw Error("bad outer pair");
      pairs++;
      const knownPair=(x===2n*Q&&z===33n*Q)||(x===15n*Q&&z===34n*Q);
      if(knownPair){known++;knownQ++;}
      else {const key=normalize(x,Q)+","+normalize(z,Q);const prev=novel[key]||{count:0,first:q,last:q};prev.count++;prev.last=q;novel[key]=prev;}
      const y3=x*x*x+D,y=root(y3,3);
      if(y*y*y===y3){
        full++;
        if(!knownPair)solved.push([String(x),String(y),String(z),q]);
      }
    }
    function visit(i,h) {
      if(i===powers.length){check(h);return;}
      for(const pp of powers[i]){
        const next=h*pp;
        if(next>limit)break;
        visit(i+1,next);
      }
    }
    visit(0,1n);
    if(knownQ!==2)throw Error("lost known pair at q="+q);
  }
  return {denominators:denominators.length,divisors:attempted,integral_discriminants:integral,square_discriminants:square,positive_outer_pairs:pairs,known_outer_pairs:known,new_outer_pairs:novel,exact_third_cubes:full,new_full_columns:solved};
}

const out = {scope: "Outer pair check over both supplied lists of necessary denominators up to 10^12 for the fixed strip D=721, E=35929.", finite2: auditOuterGap(qs(1)), infinity: auditOuterGap(qs(2))};
console.log(JSON.stringify(out, null, 2));
