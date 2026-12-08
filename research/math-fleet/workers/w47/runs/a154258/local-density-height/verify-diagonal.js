'use strict';
function verify() {
  const F = [0n, 1n];
  for (let i=2;i<=1100;++i) F.push(F[i-2]+F[i-1]);
  const L = j => 2n*F[j+1]-F[j];
  const shift = (t,c) => F[2*t+c]+F[t]**2n;
  const D = c => 1n+5n*F[c]-5n*(c%2 ? -1n : 1n);
  let identities=0, differences=0, conics=0, modularValues=0;
  for (let c=0;c<=96;++c) {
    if ((D(c)%5n+5n)%5n!==1n) throw Error('norm');
    for (let t=0;t<=200;++t) {
      const u=5n*shift(t,c)+2n*(t%2 ? -1n:1n);
      const v=F[2*t]+L(2*t+c);
      if (u*u-5n*v*v!==4n*D(c)) throw Error('conic identity');
      identities++;
      for (let step=2;step<=60;step+=2) {
        const j=2*t+step;
        if (shift(t+step,c)-shift(t,c)!==F[step]*(F[j]+L(j+c))) throw Error('difference');
        differences++;
      }
    }
  }
  const prime = p => {for(let q=2;q*q<=p;++q) if(p%q===0)return false;return p>=2};
  const mod = (x,p) => (x%p+p)%p;
  function fibmod(p){
    const f=[0,1]; let a=0,b=1;
    do {const n=(a+b)%p;a=b;b=n;f.push(b);}while(a!==0||b!==1);
    return f.slice(0,-2);
  }
  const examples=[];
  for(let p=2;p<=1100;++p) if(prime(p)){
    const f=fibmod(p), period=f.length;
    const h=(t,c)=>(f[(2*t+c)%period]+f[t%period]**2)%p;
    for(const [c,t0] of [[0,2],[1,3]]) if([2,3,5,11].includes(p)){
      const values=new Set();
      for(let t=t0,j=0;j<period;++j,t+=6) values.add(h(t,c));
      examples.push({c,t0,step:6,p,period,values:[...values].sort((a,b)=>a-b)});
    }
    if(p<7)continue;
    const sq=new Set(Array.from({length:p},(_,x)=>x*x%p));
    const chi=x=>x===0?0:sq.has(x)?1:-1;
    for(let c=0;c<=32;++c){
      const d=mod(Number(4n*D(c)%BigInt(p)),p);
      if(!d)continue;
      for(let parity=0;parity<=1;++parity){
        const forbidden=new Set();
        for(let k=0;k<p;++k){
          const x=mod(5*k+(parity?-2:2),p);
          if(chi(mod(x*x-d,p))===-chi(5))forbidden.add(k);
        }
        const zeros=1+chi(d);
        if(forbidden.size!==(p-zeros+chi(5))/2||!forbidden.size)throw Error('exact gap');
        for(let t=parity,j=0;j<period;++j,t+=2){
          if(forbidden.has(h(t,c)))throw Error('modular Fibonacci value');
          modularValues++;
        }
        conics++;
      }
    }
  }
  return {identities,differences,conics,modularValues,examples};
}
if(typeof module!=='undefined' && require.main===module) console.log(JSON.stringify(verify(),null,2));
