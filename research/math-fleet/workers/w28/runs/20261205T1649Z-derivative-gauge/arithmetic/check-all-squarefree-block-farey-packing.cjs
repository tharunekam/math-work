"use strict";
function run() {
  function check(b,m){if(!b) throw Error(m);}
  function gcd(a,b){while(b){const c=a%b;a=b;b=c;}return a;}
  function abs(x){return x<0n?-x:x;}
  const primes=[3,5,7,11,13,17,19,23,29,31,37,41].map(BigInt);
  const rows=[],keys=new Set();
  const result={positive_slopes:0,noncyclic_blocks:0,cross_determinants:0,both_noncyclic_pairs:0,strict_gcd_gains:0,enlarged_window_examples:0,positive_step_examples:0};
  for(let mask=1;mask<1<<primes.length;mask++){
    let d=1n,phi=1n,h=0;
    for(let i=0;i<primes.length;i++)if(mask>>i&1){d*=primes[i];phi*=primes[i]-1n;h++;}
    if(h>5)continue;
    const t=d-phi,g=gcd(d,phi),M=2n**BigInt(h);
    if(d<=2n*t)continue;
    const key=(d/g)+"/"+(t/g);
    check(!keys.has(key),"distinct squarefree slopes");keys.add(key);
    check((phi/g)%M===0n&&t%g===0n,"reduced parity");
    rows.push({d,phi,t,g,M});
    result.positive_slopes++;
    if(g>1n){
      result.noncyclic_blocks++;
      // Choose q=y−M*g/t². The old bound C=1 fails; the improved one holds.
      const qn=d*t-M*g,qd=t*t;
      if(qn>2n*qd){
        const deltaNumer=d*qd-qn*t;
        check(t*deltaNumer>M*qd && t*deltaNumer<=M*g*g*qd,"strictly enlarged corridor");
        // With B=1, take x=1−1/q, hence e_B=1/q and e_d/e_B=d−q*t.
        check(phi*qn-d*(qn-qd)===d*qd-qn*t,"signed defect");
        result.enlarged_window_examples++;
        if(qd>=deltaNumer)result.positive_step_examples++;
      }
    }
  }
  for(let i=0;i<rows.length;i++)for(let j=0;j<i;j++){
    const x=rows[i],y=rows[j],M=x.M<y.M?x.M:y.M;
    const D=abs(x.phi*y.t-y.phi*x.t);
    check(D===abs(x.d*y.t-y.d*x.t),"defect cross determinant");
    check(D>0n && D%(M*x.g*y.g)===0n,"enhanced gap");
    result.cross_determinants++;
    if(x.g*y.g>1n)result.strict_gcd_gains++;
    if(x.g>1n&&y.g>1n)result.both_noncyclic_pairs++;
  }
  check(result.enlarged_window_examples>0 && result.positive_step_examples>0,"unrepresented corridor");
  return result;
}
module.exports={run};
if(require.main===module)console.log(JSON.stringify(run(),null,2));
