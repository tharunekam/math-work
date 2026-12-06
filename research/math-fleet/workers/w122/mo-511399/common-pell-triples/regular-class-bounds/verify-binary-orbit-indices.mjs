function primesThrough(limit) {
  const primes=[];
  for(let p=3;p<=limit;p+=2) {
    if(primes.every(q=>q*q>p || p%q!==0)) primes.push(p);
  }
  return primes;
}

function checkHeight(h,primes) {
  const H=h*h, j=-(h+1)/2, bound=80*(h+1);
  let live=[];
  for(let s=1-bound;s<bound;s++)
    if(s!==0 && s!==j && s!==j+1) live.push(s);
  const checked=live.length;
  let last=0,tests=0;
  for(const p of primes) {
    if(!live.length) break;
    const mod=x=>(x%p+p)%p, v=H%p, A=4*(v+1)%p, E=mod(v*v-v-1);
    const g=mod((h%p)*(v-1)), a=g*A%p, b=g*E%p, N=mod(1+2*v*E);
    if(!a || !g) continue;
    function inverse(x) {
      let result=1, k=p-2;
      while(k) {
        if(k&1) result=result*x%p;
        x=x*x%p; k>>=1;
      }
      return result;
    }
    const first=mod(N+a), period=[];
    let previous=1, next=first;
    do {
      period.push(previous);
      [previous,next]=[next,mod(2*N*next-previous)];
      if(period.length>p*p) throw Error('Pell recurrence did not return');
    } while(previous!==1 || next!==first);
    const index=s=>(s%period.length+period.length)%period.length;
    const P=period[index(j)], Q=mod((period[index(j+1)]-N*P)*inverse(a));
    const u=mod((P*P-1)*inverse(a)), w=mod(N*u+P*Q);
    const C=mod((a+b+2*(N+1)*w)*inverse(g)), slope=C*inverse(A)%p;
    const squares=new Uint8Array(p);
    for(let r=0;r<p;r++) squares[r*r%p]=1;
    const admissible=period.map(v=>squares[mod(1+slope*(v*v-1))]);
    if(![0,j,j+1].every(s=>admissible[index(s)])) throw Error('A known point failed');
    const survivors=live.filter(s=>admissible[index(s)]);
    tests+=live.length;
    if(survivors.length<live.length) last=p;
    live=survivors;
  }
  return {h,checked,last,tests,survivors:live};
}

const primes=primesThrough(2000), cases=[];
for(let h=13;h<=1001;h+=2) cases.push(checkHeight(h,primes));
const output={first:13,last:1001,heights:cases.length,indices:cases.reduce((t,v)=>t+v.checked,0),
  modularTests:cases.reduce((t,v)=>t+v.tests,0),largestPrime:Math.max(...cases.map(r=>r.last)),
  unresolved:cases.flatMap(v=>v.survivors.map(s=>[v.h,s])),cases};
if(output.unresolved.length) throw Error('A further signed index survives');
console.log(JSON.stringify(output,null,2));
