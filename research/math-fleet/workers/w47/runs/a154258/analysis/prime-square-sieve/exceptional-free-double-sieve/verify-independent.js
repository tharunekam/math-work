#!/usr/bin/env node
function verify() {
  // Independent integer interval implementation. Constants e^gamma in
  // [1.781,1.782] are justified by the exact rational harmonic/atanh/Taylor
  // bounds of verify.py; deliberately round these bounds further out.
  const S=10n**15n, K=5000n,J=20000n;
  const up=(n,d)=>(n+d-1n)/d;
  const c1l=3562n*S/1000n,c1u=up(3564n*S,1000n),c2u=up(8n*1782n**2n*S,1000n**2n);
  const F0=[0n],F1=[0n],f0=[0n],f1=[0n],H0=[0n],H1=[0n],sig=[0n];
  let lo=S,hi=S;
  const min=(a,b)=>a<b?a:b,max=(a,b)=>a>b?a:b;
  for(let i=1n;i<=8n*K;i++) {
    const k=Number(i),prev=k-1,delay=Number(i-K),lag=Number(i-2n*K);
    let a,b,c=0n,d=0n;
    if(i<=3n*K){a=c1l*K/i;b=up(c1u*K,i);}
    else {a=((i-1n)*F0[prev]+f0[delay-1])/i;b=up((i-1n)*F1[prev]+f1[delay],i);}
    if(i>2n*K){c=((i-1n)*f0[prev]+F0[delay])/i;d=up((i-1n)*f1[prev]+F1[delay-1],i);}
    F0.push(max(S,a));F1.push(i===1n?b:min(F1[prev],b));f0.push(max(f0[prev],c));f1.push(min(S,d));
    if(F0[k]>F1[k]||f0[k]>f1[k])throw Error("linear enclosure");
    if(i>2n*K){
      const den=i*i*(i-1n)*(i-1n),num=K*K*(2n*i-1n);
      lo-=up(num*H1[lag],den);hi-=num*H0[lag-1]/den;
    }
    H0.push(lo*i*i/(K*K));H1.push(up(hi*i*i,K*K));
    if(H0[k]<=0n||H0[k]>H1[k])throw Error("sigma enclosure");
    const val=up(c2u*S,H0[k]);sig.push(i===1n?val:min(sig[prev],val));
  }
  const f=f0[Number(2499n*100n*K/(5000n*9n))];
  const ratio=up(100000n*S,9n*1781n);
  let ip=0n,ii=0n;
  const start=9n*J/100n,end=61n*J/100n,split=91n*J/200n;
  for(let j=start;j<end;j++){
    // exact cell weight = (1/(j/J)-100/61)/J
    const wn=61n*J-100n*j,wd=61n*j*J;
    if(j<split){
      const ix=Number((2499n*J-5000n*(j+1n))*100n*K/(5000n*J*9n));
      ip+=up(wn*F1[ix],wd);
    }else{
      const ix=Number((9999n*J-10000n*(j+1n))*100n*K/(10000n*J*9n));
      ii+=up(wn*sig[ix]*ratio,wd*S);
    }
  }
  const allowance=S/2000n;
  const dn=f-allowance,nn=ip+ii+allowance;
  const threshold=up(20001n*S,6100n)-S+up(nn*S,dn);
  if(threshold>=4n*S)throw Error("P4 inequality");
  return Object.fromEntries(Object.entries({scale:S,mesh:K,quadrature:J,rows:8n*K,cells:end-start,linear_lower:f,prime_integral_upper:ip,integer_integral_upper:ii,integer_ratio_upper:ratio,threshold_upper:threshold,exit:0}).map(([k,v])=>[k,typeof v==="bigint"?v.toString():v]));
}
console.log(JSON.stringify(verify(),null,2));
