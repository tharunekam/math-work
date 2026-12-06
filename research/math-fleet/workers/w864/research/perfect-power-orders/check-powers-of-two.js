'use strict';
function audit(j){
  function pow(a,e,n){let v=1n;for(const s of e.toString(2)){v=v*v%n;if(s==='1')v=v*a%n;}return v;}
  function gcd(a,b){while(b)[a,b]=[b,a%b];return a<0n?-a:a;}
  const proven=new Set([2n]);
  function prime(p){if(proven.has(p))return;
    const c=j.memo[p];if(!c||p<3n)throw Error('prime certificate');
    const qs=c.factors.map(BigInt),a=BigInt(c.a);
    if(qs.reduce((a,b)=>a*b,1n)!==p-1n||pow(a,p-1n,p)!==1n)throw Error('factor');
    for(const q of new Set(qs)){prime(q);if(gcd(pow(a,(p-1n)/q,p)-1n,p)!==1n)throw Error('Lucas');}
    proven.add(p);}
  const low=[];
  for(const [L,required] of [[16n,3],[256n,4]]){
    let n=3n**L-1n;while(n%2n===0n)n/=2n;
    const eligible=[];
    for(const row of j.rows){
      const p=BigInt(row.p);prime(p);if(n%p)continue;
      n/=p;if(n%p===0n)throw Error('odd part not squarefree');
      let d=p-1n;while(d%2n===0n)d/=2n;
      let z=pow(2n,d,p),w=0;for(;z!==1n;w++)z=z*z%p;
      if(w!==row.v)throw Error('order2');
      if(w===required)eligible.push(String(p));
    }
    if(n!==1n||eligible.length!==1||eligible[0]!==String(L+1n))throw Error('low part');
    low.push({L:String(L),required,eligible});
  }
  for(const a of j.fermat){
    const p=BigInt(a.p),v=BigInt(a.v),rem=BigInt(a.r);prime(p);
    if(pow(2n,2n**BigInt(a.n),p)!==p-1n||v!==((p-1n)&(1n-p))||rem===1n||pow(3n,v,p)!==rem)throw Error('higher Fermat');
  }
  return {low,additionalFermat:j.fermat.map(x=>x.n),certifiedPrimes:proven.size};
}
if(require.main===module)console.log(JSON.stringify(audit(JSON.parse(require('fs').readFileSync(process.argv[2],'utf8')))));
