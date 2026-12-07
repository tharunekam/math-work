export function checkTerminalCubeFibers(routes) {
  function powMod(x,e,p){let y=1;while(e){if(e%2)y=y*x%p;x=x*x%p;e=Math.floor(e/2);}return y;}
  const prime=p=>p>=2&&Array.from({length:Math.floor(Math.sqrt(p))-1},(_,i)=>i+2).every(d=>p%d!==0);
  const witnesses=[];
  for(const route of routes){
    for(let gap=1;gap<route.modulus;gap+=3){
      const item=route.chosen.find(x=>x.excluded_residues.includes(gap%x.order));
      if(!item)throw Error("uncovered length gap");const p=item.prime;
      if(!prime(p)||powMod(10,route.modulus,p)!==1)throw Error("invalid periodic base prime");
      const P=Number(BigInt(route.P)%BigInt(p)),C=Number(BigInt(route.C)%BigInt(p));
      const H=powMod(10,gap,p),A=(100*P%p)*C%p*H%p,B=10*((P+100)%p)%p*H%p;
      const n=(B*B%p-(4*A*P)%p+p)%p;
      if(!A||!P||!n)throw Error("non-etale or nonunit fiber");
      let v=0;while(v<p && v*v%p!==n)v++;
      const split=v<p;
      const twoA=2*A%p,inv=powMod(twoA,p-2,p),m=split?0:n;
      const root=split?[(p-B+v)%p*inv%p,0]:[(p-B)%p*inv%p,inv];
      const mul=(a,b)=>[(a[0]*b[0]+m*(a[1]*b[1]%p))%p,(a[0]*b[1]+a[1]*b[0])%p];
      const val=mul(root,root);if((A*val[0]+B*root[0]+P)%p||(A*val[1]+B*root[1])%p)throw Error("constructed element is not a root");
      let y=[1,0],x=root,e=(p*p-1)/3;while(e){if(e%2)y=mul(y,x);x=mul(x,x);e=Math.floor(e/2);}
      if(y[0]===1 && y[1]===0)throw Error("selected root is a cube");
      witnesses.push({prefix:route.P,code:route.C,period:route.modulus,gap_residue:gap,prime:p,split,quadratic_nonresidue:m,root,power:y});
    }
  }
  return witnesses;
}
