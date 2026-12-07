function replay(){
 const ok=(v)=>{if(!v)throw new Error("certificate assertion failed")};
 const gcd=(a,b)=>{a=Math.abs(a);b=Math.abs(b);while(b){[a,b]=[b,a%b]}return a};
 const lcm=(a,b)=>a/gcd(a,b)*b;
 const factor=(v)=>{const a=[];for(let p=2;p<=v/p;p++){if(v%p===0){let k=0;do{v/=p;k++}while(v%p===0);a.push([p,k])}}if(v>1)a.push([v,1]);return a};
 const tau=v=>factor(v).reduce((a,[p,k])=>a*(k+1),1);
 const phi=v=>factor(v).reduce((a,[p,k])=>a*(p-1)*p**(k-1),1);
 const prime=v=>v>=2&&factor(v).length===1&&factor(v)[0][0]===v;
 const powmod=(a,b,m)=>{a%=m;let z=1n;while(b){if(b&1n)z=z*a%m;a=a*a%m;b>>=1n}return z};
 const W=360360,M=W*17, rows=[];
 for(const [j,A,B,d,b,e,R] of [[14,238,238,11,2,60929,3539],[28,476,14,3,23,42591,4325351],[30,510,170,7,2,2723,19441],[16,136,4,7,33,56824590641,1894889]]){
   const D=A/B,tB=tau(B),L=lcm(M,A*A),ph=phi(L),H=BigInt(d)*BigInt(tB)*BigInt(L)*BigInt(ph);
   const bigL=BigInt(L);
   const gap=Number(BigInt(B)*BigInt(b)**BigInt(d)+BigInt(j));
   ok(Number.isInteger(D)&&gcd(R,L)===1&&e%d===0&&tB*(e+1)===gap+2);
   let nr;
   for(let h=0;h<4;h++){
      const y=BigInt(b)+H*BigInt(h);
      const k=BigInt(B)*y**BigInt(d)+BigInt(j);
      ok((k+2n)%BigInt(tB)===0n);
      const ee=(k+2n)/BigInt(tB)-1n;
      ok(ee%BigInt(d)===0n&&ee%BigInt(ph)===BigInt(e)%BigInt(ph));
      const r=Number((BigInt(B)*powmod(BigInt(R),ee,bigL)+k)%bigL);
      ok(r%W===0&&r%17===j%17);
      const m=(r-j+L)%L;
      ok(m%A===0&&gcd(m/A,A)===1);
      if(h===0)nr=r;else ok(nr===r)
   }
   let pr=R;while(pr<=Math.max(b,D,13)||!prime(pr))pr+=L;
   ok(Number((BigInt(B)*powmod(BigInt(pr),BigInt(e),bigL)+BigInt(gap))%bigL)===nr);
   const profile=m=>{const out=[];for(let t=1;t<=2*tau(m);t++){const v=2*tau(gcd(nr-t,m))-t-2;out.push([t,v])}return out};
   const pm=profile(M),pl=profile(L);
   ok(pm.every(([t,v])=>v<=0)&&pl.every(([t,v])=>v<=0)&&3*tau(A)>j+2);
   rows.push({j,A,B,d,b,e,R,D,L,H:H.toString(),gap,prime:pr,n_mod_M:nr%M,n_mod_L:nr,cofactor_mod_A:((nr-j+L)%L/A)%A,lower:3*tau(A),budget:j+2,M_checks:pm.length,M_max_excess:Math.max(...pm.map(x=>x[1])),L_checks:pl.length,L_failures:pl.filter(x=>x[1]>0)});
 }
 return {rows,period_checks:16};
}
console.log(JSON.stringify(replay(), null, 2));
