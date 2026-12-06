// Exact continued-fraction cycles for H^2-DV^2=626^2 on three integral square classes.
function floorRoot(n) {
  let r=BigInt(Math.floor(Math.sqrt(Number(n))));
  while ((r+1n)**2n<=n) r++;
  while (r*r>n) r--;
  return r;
}

function primesThrough(limit) {
  const out=[];
  for(let p=3;p<=limit;p+=2){
    let prime=true;
    for(let j=3;j*j<=p;j+=2) if(p%j===0){prime=false;break;}
    if(prime) out.push(p);
  }
  return out;
}

function cycle(radicand,m,z,K,primes) {
  const D=BigInt(radicand),s=Number(floorRoot(D)),M=primes.reduce((n,p)=>n*BigInt(p),1n);
  const a0=Math.floor((s-z)/m),g=K/Math.sqrt(m),p0=m*a0+z;
  if(!Number.isInteger(g)||m>=s||s>=2**48||a0<1||BigInt(z*z)%BigInt(m)!==D%BigInt(m))throw Error('invalid initial line');
  const q0=Number((D-BigInt(p0)**2n)/BigInt(m));
  const id=()=>[1n,0n,0n,1n];
  const mul=(a,b)=>[(a[0]*b[0]+a[1]*b[2])%M,(a[0]*b[1]+a[1]*b[3])%M,
                      (a[2]*b[0]+a[3]*b[2])%M,(a[2]*b[1]+a[3]*b[3])%M];
  const levels=[];let block=[1,0,0,1],used=0;
  function flush() {
    if(!used)return;
    let result=block.map(BigInt),i=0;
    while(levels[i]){result=mul(levels[i],result);levels[i++]=null;}
    levels[i]=result;block=[1,0,0,1];used=0;
  }
  function product(){
    let result=id();
    for(let i=levels.length-1;i>=0;i--)if(levels[i])result=mul(result,levels[i]);
    return mul(result,block.map(BigInt));
  }
  let P=p0,Q=q0,lastQ=m,even=false,length=0;const anchors=[];
  do {
    if(even&&Q===1){const a=product();anchors.push({offset:length,v:[String(a[0]),String(a[2])]});}
    const a=Math.floor((s+P)/Q),nextP=a*Q-P,nextQ=lastQ+a*(P-nextP);
    if(a*Math.max(block[0],block[2])+Math.max(block[1],block[3])>2**44)flush();
    const u=block[0]*a+block[1],v=block[2]*a+block[3];
    block[1]=block[0];block[0]=u;block[3]=block[2];block[2]=v;used++;
    lastQ=Q;P=nextP;Q=nextQ;even=!even;
    if(++length>=225000000)throw Error('cycle cap');
  }while(P!==p0||Q!==q0||even);
  if(BigInt(Q)*BigInt(lastQ)+BigInt(P)**2n!==D)throw Error('endpoint mismatch');
  return {D:String(D),m,z,K,M:String(M),p0,q0,length,anchors,w:[String(BigInt(g)*BigInt(p0)),String(BigInt(g)*BigInt(m))],R:product().map(String)};
}

function filterCycle(c,row,primes,indexModulus) {
  return c.anchors.map((anchor,index)=>{
    const conditions=[];
    for(const p of primes){
      const P=BigInt(p),red=x=>Number(BigInt(x)%P),[a,b,u,v]=c.R.map(red),[f,g]=c.w.map(red);
      const sq=new Uint8Array(p),allowed=new Uint8Array(p);
      for(let j=0;j<p;j++)sq[j*j%p]=1;
      const classes=row.squarefree.map(red),coef=row.abc.map(x=>x%p);
      for(let x=0;x<p;x++){
        if(coef.every((n,i)=>{const value=(1+n*x)%p;return classes[i]?sq[value*classes[i]%p]===1:value===0;}))
          allowed[(2*coef[0]*coef[1]*x+coef[0]+coef[1])%p]=1;
      }
      const [x0,y0]=anchor.v.map(red);let x=x0,y=y0,period=0;const good=[];
      do {
        if(allowed[(f*x+g*y)%p])good.push(period);
        [x,y]=[(a*x+b*y)%p,(u*x+v*y)%p];
        if(++period>p*p)throw Error('noninvertible transfer');
      }while(x!==x0||y!==y0);
      if(indexModulus%period===0)conditions.push({p,period,good});
    }
    conditions.sort((a,b)=>a.good.length/a.period-b.good.length/b.period||a.p-b.p);
    let active=Array.from({length:indexModulus},(_,n)=>n);const steps=[];
    for(const q of conditions){
      if(!active.length)break;
      const good=new Uint8Array(q.period);for(const n of q.good)good[n]=1;
      const survivors=active.filter(n=>good[n%q.period]);
      if(survivors.length<active.length)steps.push({p:q.p,period:q.period,before:active.length,after:survivors.length});
      active=survivors;
    }
    return {index,indexModulus,steps,remaining:active.length};
  });
}
export {floorRoot,primesThrough,cycle,filterCycle};
