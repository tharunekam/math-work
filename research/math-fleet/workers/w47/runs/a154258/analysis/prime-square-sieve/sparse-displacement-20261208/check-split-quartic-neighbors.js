"use strict";
// Complete finite-field checks of the split-prime quartic and all conditioned index classes.
function crossCheck() {
  const gcd=(a,b)=>b?gcd(b,a%b):a;
  const prime=n=>{for(let d=2;d*d<=n;d++)if(n%d===0)return false;return n>1;};
  const groups=[],used=[],D=[-9,-7,-5,-3,-2,-1,1,2,3,5,7,9];
  let q=12059;
  for(let group=0;group<6;group++) {
    const items=[];
    while(items.length<2) {
      const p=q;q+=60;
      if(!prime(p)||used.some(v=>gcd((p-1)/2,v)>1))continue;
      const red=x=>((x%p)+p)%p,mul=(x,y)=>red(x*y);
      function pow(x,e){let out=1;while(e){if(e%2)out=mul(out,x);x=mul(x,x);e=Math.floor(e/2);}return out;}
      const sr=pow(5,(p+1)/4);if(mul(sr,sr)!==5)throw Error("sqrt five");
      const a=mul(sr+1,(p+1)/2),b=red(1-a);
      if(mul(a,b)!==p-1)throw Error("roots");
      const X=[],fib=[],qr=new Uint8Array(p);
      let t=1,v=1;for(let k=0;k<p-1;k++){X.push(t);fib.push(mul(red(t-v),pow(sr,p-2)));t=mul(t,a);v=mul(v,b);}
      for(let k=1;k<p;k++)qr[mul(k,k)]=1;
      const z=fib.findIndex((n,i)=>i>0&&n===0);const order=z<0?p-1:z;
      if(order<=100*Math.sqrt(p))continue;
      const H=new Set(X.filter((_,i)=>i%2===0)).size;
      if(order!==2*H)throw Error("rank/coset order");
      const fractions=[];let tests=0;
      for(const d of D){
        const s=pow(a,(p-1+d)%(p-1)),ss=mul(s,s),inverse=pow(ss,p-2),eta=Math.abs(d)%2?-1:1;
        if(ss===1||ss===p-1)throw Error("degenerate");
        let shifts=[0,0],zeros=[0,0],characters=[0,0];
        for(let k=0;k<p-1;k++){
          const e=k%2?-1:1,t2=mul(X[k],X[k]),t4=mul(t2,t2),u=fib[(k+d+p-1)%(p-1)],D0=red(mul(u,u)-mul(fib[k],fib[k]));
          const P=red(mul(ss-1,t4)+mul(2*e*(1-eta),t2)+inverse-1);
          if(mul(mul(5,t2),D0)!==P)throw Error("quartic mismatch");
          const j=k%2;
          shifts[j]+=qr[D0];zeros[j]+=D0===0?1:0;characters[j]+=D0===0?0:qr[D0]?1:-1;tests++;
        }
        const repeats=((p-1)/2)/H;
        for(let i=0;i<2;i++){
          if(3*shifts[i]<(p-1)/2||zeros[i]/repeats>4||Math.abs(characters[i])/repeats>4*Math.sqrt(p)+1)throw Error("coset estimate");
        }
        fractions.push({d,square_counts:shifts,zero_counts:zeros,coset_character_sums:characters.map(x=>x/repeats)});
      }
      items.push({q:p,rank:order,coset_size:H,odd_period_bound:(p-1)/2,checked:tests,conditioned_index_counts:fractions});
    }
    groups.push(items);used.push(...items.map(r=>r.odd_period_bound));
  }
  return {modulus_classes:"q = -1 mod 60; odd parts coprime across groups",groups,total_original_residue_checks:groups.flat().reduce((s,r)=>s+r.checked,0),displacements:D,exit:0};
}
if(typeof module!=="undefined")module.exports={crossCheck};
