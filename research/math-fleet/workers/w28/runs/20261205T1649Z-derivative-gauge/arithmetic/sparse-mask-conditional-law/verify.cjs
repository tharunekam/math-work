'use strict';
const primes=[3n,5n,7n,11n,13n,17n,19n,23n,29n], N=1<<primes.length;
const denominator=primes.reduce((a,b)=>a*b,1n);
function check(ok,message){if(!ok)throw Error(message);}
const words=Array.from({length:N},(_,mask)=>{
  let num=1n,den=1n,sum=0n,ordinary=1n;
  for(const [j,p] of primes.entries())if(mask&(1<<j)){num*=p-1n;den*=p;sum+=denominator/p;}else ordinary*=p-1n;
  return {mask,num,den,sum,ordinary};
});
function value(x,y,D){
  const u=x.num*(D/x.den),v=y.num*(D/y.den);
  return [2n*u*D+v*v,3n*D*D-u*v];
}
function commonMasks(){
  let pairs=0,positive=0,comparisons=0;
  const actual=Array(N).fill(0n),envelope=Array(N).fill(0n);
  for(let S=0;S<N;S++){let A=S;for(;;){
    pairs++;let w=1n,seen=0;
    for(const [j,p] of primes.entries()){const b=1<<j,h=seen%2?1n:2n;
      if(A&b){w*=h;seen++;}else w*=S&b?2n-h:p-2n;}
    if(w)positive++;actual[A]+=w;envelope[S]+=w;
    const x=words[A],y=words[S],F=value(x,y,y.den);
    for(const k of [0,2,5,7,9]){
      const lower=(1<<k)-1,u=words[A&lower],v=words[S&lower],D=v.den,t=words[S&~lower].sum;
      check(D%u.den===0n,'common prefix denominator');
      const loss=u.num*x.den-x.num*u.den;
      check(loss>=0n&&loss*denominator<=t*x.den*u.den,'Euler loss');
      const f=value(u,v,D),cross=f[0]*F[1]-F[0]*f[1];
      check(f[0]<=3n*D*D&&f[1]>0n&&f[1]<=3n*D*D,'height');
      check(cross>=0n&&cross*denominator<=4n*t*f[1]*F[1],'rational function loss');
      comparisons++;
    }
    if(A===0)break;A=(A-1)&S;
  }}
  for(let m=0;m<N;m++){let a=1n,b=1n,seen=0;for(const[j,p]of primes.entries()){
    const h=seen%2?1n:2n;if(m&(1<<j)){a*=h;b*=2n;seen++;}else{a*=p-h;b*=p-2n;}}
    check(actual[m]===a&&envelope[m]===b,'conditional-law and envelope marginals');}
  check(actual.reduce((a,b)=>a+b,0n)===denominator,'mass');
  return{pairs,positive,comparisons,marginals:2*N};
}
function fraction(n,d=1n){let a=n<0n?-n:n,b=d;while(b)[a,b]=[b,a%b];return [n/a,d/a];}
const add=(a,b)=>fraction(a[0]*b[1]+a[1]*b[0],a[1]*b[1]);
const times=(a,b)=>fraction(a[0]*b[0],a[1]*b[1]);
const sub=(a,b)=>add(a,[-b[0],b[1]]);
const le=(a,b)=>a[0]*b[1]<=b[0]*a[1], show=a=>a.map(String).join('/');
function conditioned(radius,C){
  const zero=fraction(0n),one=fraction(1n),keys=[fraction(1n,2n),one,fraction(2n)];
  const rows=words.filter(v=>{const d=10n*v.num-7n*v.den;return (d<0n?-d:d)*radius<=10n*v.den;});
  const W=rows.reduce((n,v)=>n+v.ordinary,0n),prefix=Array.from({length:10},()=>new Map());
  for(const r of rows)for(let j=0;j<=9;j++){const k=r.mask&((1<<j)-1);prefix[j].set(k,(prefix[j].get(k)||0n)+r.ordinary);}
  let expected=zero;const hist=Array(10).fill(zero),stops=keys.map(()=>[zero,zero,zero]);
  for(const row of rows){
    let total=zero,poly=[one];const weight=fraction(row.ordinary,W);
    for(const[j,p]of primes.entries()){
      const bit=1<<j,k=row.mask&(bit-1),q=fraction(prefix[j+1].get(k|bit)||0n,prefix[j].get(k)),cap=fraction(C,p);
      const excess=le(q,cap)?zero:sub(q,cap);total=add(total,excess);
      if((row.mask&bit)&&excess[0]){
        const extra=fraction(excess[0]*q[1],excess[1]*q[0]),next=Array(poly.length+1).fill(zero);
        poly.forEach((v,s)=>{next[s]=add(next[s],times(v,sub(one,extra)));next[s+1]=add(next[s+1],times(v,extra));});poly=next;
      }
    }
    expected=add(expected,times(weight,total));
    poly.forEach((v,s)=>{const weighted=times(weight,v);hist[s]=add(hist[s],weighted);
      keys.forEach((K,i)=>{for(const r of [1,2,3])if(s>r&&le(total,K))stops[i][r-1]=add(stops[i][r-1],weighted);});});
  }
  const compact=[];for(const r of [0,1,2,3]){let bound=0n;
    for(let s=0;s<N;s++){if(!rows.some(v=>(v.mask&~s).toString(2).replace(/0/g,'').length<=r))continue;let w=1n;
      for(const[j,p]of primes.entries())w*=s&(1<<j)?C:p-C;bound+=w;}
    const lhs=hist.slice(0,r+1).reduce(add,zero),rhs=fraction(bound,denominator);
    check(le(lhs,rhs),'compact-set inequality');compact.push([r,show(lhs),show(rhs)]);
  }
  keys.forEach((K,i)=>{for(const r of [1,2,3])check(le(stops[i][r-1],fraction(K[0],K[1]*BigInt(r))),'stopped compensation');});
  check(show(hist.reduce(add,zero))==='1/1','conditional mass');
  check(show(expected)===show(hist.reduce((a,v,i)=>add(a,times(fraction(BigInt(i)),v)),zero)),'compensation identity');
  return{radius:'1/'+radius,intensity:Number(C),admissible:rows.length,actualProbability:show(fraction(W,denominator)),expectedExcess:show(expected),compact,stoppedBounds:9};
}
function run(){const windows=[];for(const r of [16n,32n,64n,128n])for(const C of [1n,2n])windows.push(conditioned(r,C));return{common:commonMasks(),windows};}
module.exports={run};if(require.main===module){const output=run();require('node:assert/strict').deepEqual(output,require('./finite-replay.json'));console.log(JSON.stringify(output));}
