"use strict";
function main(){
  "use strict";
  let state=0x7111208;
  const rnd=n=>{state=(Math.imul(state,1664525)+1013904223)>>>0;return state%n};
  const C={supports:0,partialDirectionChecks:0,fullDirectionChecks:0,shearRationalChecks:0,polynomials:0,multiplicityPointChecks:0,multiplicitySumChecks:0,positivePropagationChecks:0,carryRows:0,carryPointChecks:0,carrySegmentChecks:0,carryBudgetChecks:0,signedRows:0,partialNotFullControls:0,structuredParameterChecks:0,failures:0};
  const check=(b,why)=>{if(!b)throw Error(why)};
  const mod=(n,p)=>((n%p)+p)%p;
  const pow=(a,b)=>a**b;
  const grid=(p,h)=>Array.from({length:p**h},(_,i)=>Array.from({length:h},(_,j)=>Math.floor(i/(p**j))%p));
  const index=(v,p)=>v.reduceRight((a,x)=>a*p+x,0);
  const bceil=r=>{let k=0,v=1;while(v<r){v*=2;k++}return k};
  const bn=BigInt;
  const bp=(x,e)=>bn(x)**bn(e);
  function dirCheck(p,h,bits){
    const r=h+1,vs=grid(p,h),N=p**r,sz=bits.reduce((a,x)=>a+x,0);
    const mx=vs.map(v=>Math.max(...vs.map(w=>Array.from({length:p},(_,j)=>bits[index([...w.map((a,i)=>mod(a+j*v[i],p)),j],p)]).reduce((a,x)=>a+x,0))));
    C.supports++;
    for(let t=2;t<=p;t++){
      const m=mx.filter(x=>x>=t).length;if(!m)continue;
      const denom=(t-1)*p**(h-1)+m;
      check(bn(sz)*bp(denom,r)>=bp(t*m,r),"direct partial bound");
      const b=bceil(r),base=t*(r-1)*p,den=r*(t-1)+(r-1)*p;
      check(bn(sz)*bn(2*b*p**h)*bp(den,r)>=bn(m)*bp(base,r),"linear partial bound");
      C.partialDirectionChecks++;
      if(t===p){check(sz*6*2**r*b>=p*m,"full direction bound");C.fullDirectionChecks++}
    }
  }
  for(const [p,h] of [[2,1],[2,2],[3,1]]){const N=p**(h+1);for(let i=0;i<2**N;i++)dirCheck(p,h,Array.from({length:N},(_,j)=>(i>>j)&1))}
  for(const [p,h] of [[3,2],[5,1],[5,2],[7,1]])for(let i=0;i<180;i++){
    const N=p**(h+1),threshold=10+rnd(91);const bits=Array.from({length:N},()=>rnd(100)<threshold?1:0);
    // Add some deliberately selected partial lines to make positive controls common.
    const v=grid(p,h)[rnd(p**h)],w=grid(p,h)[rnd(p**h)];
    for(let j=0;j<2+rnd(p-1);j++){bits[index([...w.map((a,l)=>mod(a+j*v[l],p)),j%p],p)]=1}
    dirCheck(p,h,bits);
  }
  for(let r=2;r<=12;r++)for(let p=2;p<=13;p++)for(let m=1;m<=Math.min(50,p**(r-1));m++){
    const U=bp(p,r-1),a=(U+bn(m)-1n)/bn(m),b=bceil(r);
    // Bound the uncovered fraction after one block exactly. Large exponents
    // need only Bernoulli's equivalent (1-x)^ceil(1/x)<=1/2.
    if(a<=1500n){check(2n*(U-bn(m))**a<=U**a,"shear coverage");C.shearRationalChecks++}
    check(3n*bp(2*r-2,r)>=bp(2*r-1,r),"Bernoulli factor");
    check(2**b>=r,"binary logarithm");
  }
  const exps=(h,D)=>{let a=[];function rec(v,remaining){if(v.length===h){a.push(v);return}for(let j=0;j<=remaining;j++)rec([...v,j],remaining-j)}rec([],D);return a.sort((x,y)=>x.reduce((a,b)=>a+b,0)-y.reduce((a,b)=>a+b,0))};
  const deg=v=>v.reduce((a,b)=>a+b,0);
  const comb=(n,k)=>{if(k>n)return 0;let z=1;for(let i=1;i<=k;i++)z=z*(n-i+1)/i;return z};
  function mult(poly,x,p,D){
    for(const a of exps(x.length,D)){
      let val=0;
      for(const [e,c] of poly){if(a.some((k,i)=>k>e[i]))continue;let v=c;for(let i=0;i<a.length;i++)v=mod(v*comb(e[i],a[i])*pow(x[i],e[i]-a[i]),p);val=mod(val+v,p)}
      if(val!==0)return deg(a);
    }
    throw Error("zero polynomial in multiplicity calculation");
  }
  for(const [p,r,D,limit] of [[2,2,3,1024],[3,2,2,729],[2,3,2,1024],[3,3,2,320],[5,2,3,350]]){
    const mons=exps(r,D),vs=grid(p,r-1),points=grid(p,r),total=p**mons.length;
    for(let iter=1;iter<=limit;iter++){
      const co=iter<total&&limit>=total-1?Array.from({length:mons.length},(_,i)=>Math.floor(iter/p**i)%p):mons.map(()=>rnd(p));
      const poly=mons.map((e,i)=>[e,co[i]]).filter(x=>x[1]);if(!poly.length)continue;
      const e=Math.max(...poly.map(x=>deg(x[0]))),mults=points.map(x=>mult(poly,x,p,e));
      C.polynomials++;C.multiplicityPointChecks+=points.length;
      check(mults.reduce((a,b)=>a+b,0)<=e*p**(r-1),"multiplicity Schwartz-Zippel");C.multiplicitySumChecks++;
      const top=poly.filter(x=>deg(x[0])===e).map(([a,c])=>[a.slice(0,-1),c]);
      for(const v of vs){
        const a=mult(top,v,p,e);
        for(const w of vs){
          const line=Array.from({length:p},(_,j)=>mults[index([...w.map((z,i)=>mod(z+j*v[i],p)),j],p)]);
          for(let s=1;s<=e;s++){const t=line.filter(x=>x>=s).length;if(t<2)continue;const A=Math.ceil((t*s-e)/(t-1));if(A<=0)continue;check(a>=A,"leading multiplicity propagation");C.positivePropagationChecks++}
        }
      }
    }
  }
  const floor=(x,y)=>{let q=x/y;return x%y<0n?q-1n:q},abs=x=>x<0n?-x:x,ceil=(x,y)=>(x+y-1n)/y;
  function digits(x,B){let y=[];for(const b of B){const q=floor(x,b);y.push(x-q*b);x=q}return [...y,x]}
  function carryRow(p,B,v,a,x){
    const h=B.length, w=[1n];for(const b of B)w.push(w.at(-1)*b);
    const D=[0n],Y=[0n],z=digits(x,B);
    for(let i=0;i<h;i++){D.push(D[i]+v[i]*w[i]);Y.push(Y[i]+z[i]*w[i])}
    const d=a*w[h]+D[h];check(d>0n&&a%bn(p)!==0n,"positive direction");
    const c=[];const actual=[];for(let j=0;j<p;j++){
      const carry=D.map((d,i)=>floor(Y[i]+bn(j)*d,w[i]));c.push(carry);
      const dg=digits(x+bn(j)*d,B);actual.push(dg);
      for(let i=0;i<h;i++)check(dg[i]===z[i]+bn(j)*v[i]+carry[i]-B[i]*carry[i+1],"carry identity");
      check(dg[h]===z[h]+bn(j)*a+carry[h],"top carry identity");
      C.carryPointChecks++;
    }
    let segments=1,longest=1,start=0;
    for(let j=1;j<=p;j++)if(j===p||c[j].some((u,i)=>u!==c[j-1][i])){
      for(let k=start;k<j;k++)for(let i=0;i<=h;i++){const s=i<h?v[i]:a;check(actual[k][i]-actual[start][i]===bn(k-start)*s,"segment affine line");C.carrySegmentChecks++}
      longest=Math.max(longest,j-start);if(j<p)segments++;start=j;
    }
    const bound=1n+D.slice(1).reduce((acc,d,i)=>acc+ceil(bn(p-1)*abs(d),w[i+1]),0n);
    check(bn(segments)<=bound&&bn(longest)>=ceil(bn(p),bound),"carry segment budget");
    for(let i=1;i<=h;i++){
      for(let j=1;j<p;j++)check(D[i]>=0n?c[j][i]>=c[j-1][i]:c[j][i]<=c[j-1][i],"monotonic carry");
    }
    C.carryRows++;C.carryBudgetChecks++;if(v.some(x=>x<0n)||x<0n)C.signedRows++;
    return {bound,longest};
  }
  for(let i=0;i<2000;i++){
    const h=1+rnd(5),p=[2,3,5,7,11,13,17,19][rnd(8)],B=Array.from({length:h},()=>bn(2+rnd(300)));
    const v=B.map(b=>{const M=i%3===0?Math.ceil(Number(b)/p*2):Number(b)*2;return bn(rnd(2*M+1)-M)});
    const a=bn(20*p+1),x=(i%2===0?-1n:1n)*(10n**70n+bn(rnd(100000)));
    carryRow(p,B,v,a,x);
  }
  const neg=carryRow(11,[100n],[20n],1n,0n);
  check(10n*20n>=100n&&neg.longest>=4&&neg.longest<11,"partial line despite no full good shift");C.partialNotFullControls++;
  for(let h=1;h<=40;h++)for(const J of [4n,5n,7n])for(const mult of [1n,2n]){
    const r=h+1,C0=6n*bp(2,r)*bn(bceil(r)),A=C0*(2n*J)**bn(h),p=A*mult;
    const Q=p*J-1n,B=2n*(p-1n)*Q+1n,n=2n*B**bn(h),m=(p*J)**bn(h);
    check(Q<B-1n&&B<=2n*J*p*p,"box capacity");
    check(p>=C0*(2n*J)**bn(h)&&2n*m*m*bp(2,h)>=n*J**bn(h),"matching and density");
    check(2n*(B-(p-1n)*Q)>=B,"good probability");
    C.structuredParameterChecks++;
  }
  return C;
}
if(require.main===module) process.stdout.write(JSON.stringify(main(),null,2)+"\n");
module.exports={main};
