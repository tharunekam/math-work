export function cubicCover(P,C,M,limit) {
  if(M%3||limit>100000||M<=0)throw Error("unsupported cover");
  let target=[];for(let k=1;k<M;k+=3)target.push(k);
  const primes=[];for(let p=7;p<=limit;p++){let ok=true;for(let d=2;d*d<=p;d++)if(p%d===0){ok=false;break;}if(ok)primes.push(p);}
  const good=[];
  function modpow(b,e,p){let a=1;while(e){if(e%2)a=a*b%p;b=b*b%p;e=Math.floor(e/2);}return a;}
  for(const p of primes){
    const pp=Number(BigInt(P)%BigInt(p)),cc=Number(BigInt(C)%BigInt(p));
    if(!pp||!cc||modpow(10,M,p)!==1)continue;
    let o=1,h=10%p;while(h!==1){h=h*10%p;o++;}
    const flags=new Uint8Array(o);let H=1;
    for(let k=0;k<o;k++,H=H*10%p){
      const A=(100*pp%p)*cc%p*H%p,B=10*((pp+100)%p)%p*H%p,D=pp;
      if((B*B-4*A*D)%p===0)continue;
      const ai=modpow(A,p-2,p), xcoef=(p-B*ai%p)%p,constant=(p-D*ai%p)%p;
      const prod=(u,v)=>{const t=u[1]*v[1]%p;
        return [(u[0]*v[0]+t*constant)%p,(u[0]*v[1]+u[1]*v[0]+t*xcoef)%p];};
      let u=[1,0],v=[0,1],e=(p*p-1)/3;
      while(e){if(e%2)u=prod(u,v);v=prod(v,v);e=Math.floor(e/2);}
      if(u[0]!==1||u[1]!==0)flags[k]=1;
    }
    if(flags.some(x=>x))good.push({p,o,flags});
  }
  const chosen=[];
  while(target.length){
    let best=null,max=0;for(const g of good){let n=0;for(const k of target)n+=g.flags[k%g.o];if(n>max){max=n;best=g;}}
    if(!max)break;
    const prev=target;target=prev.filter(k=>!best.flags[k%best.o]);
    chosen.push({prime:best.p,order:best.o,excluded_residues:Array.from(best.flags.entries()).filter(x=>x[1]).map(x=>x[0]),newly_covered:max});
  }
  return {P:String(P),C:String(C),modulus:M,prime_bound:limit,chosen,remaining:target};
}
