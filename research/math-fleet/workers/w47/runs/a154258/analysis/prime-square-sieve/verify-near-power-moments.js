"use strict";
function verifyNearPowerMoments() {
  const primes=[7,11,13,17], fib=[0,1]; for(let i=2;i<=13;i++) fib.push(fib[i-1]+fib[i-2]);
  const vals=[];for(let s=4;s<=7;s++)for(let t=8;t<=9;t++)vals.push(fib[s]+fib[t]**2);
  const assert=(b,msg)=>{if(!b)throw Error(msg)};
  const mul=a=>a.reduce((x,y)=>x*y,1);
  const Q=mul(primes), units=mul(primes.map(q=>q-1)), roots=[];
  for(let x=1;x<Q;x++)if(primes.every(q=>x%q))roots.push(x);
  assert(roots.length===units && new Set(vals).size===vals.length,"setup");
  const mod=(x,q)=>((x%q)+q)%q;
  let cases=0, direct=0, subsets=0, gaps=0, covChecks=0, diagonal=0;
  for(const u of [2,3,11,21,89,177]){
    const bad=(q,v,x)=>mod(x*x-(v-u),q)===0;
    for(const v of vals)for(const w of vals)for(const [Y1,Y2] of [[0,4],[1,4],[2,3],[4,4]]){
      const sizes=primes.map((q,h)=>Array.from({length:q-1},(_,i)=>i+1).filter(x=>(h<Y1&&bad(q,v,x))||(h<Y2&&bad(q,w,x))).length);
      assert(sizes.every(s=>s<=4),"union");
      let actual=0;
      for(const x of roots){direct++;if(primes.every((q,h)=>!(h<Y1&&bad(q,v,x%q))&&!(h<Y2&&bad(q,w,x%q))))actual++;}
      const exact=mul(primes.map((q,h)=>q-1-sizes[h]));
      assert(actual===exact,"CRT joint count");cases++;
      let sums=[0,0,0,0,0];
      for(let mask=0;mask<16;mask++){let k=0,n=1;for(let h=0;h<4;h++){const on=(mask>>h)&1;k+=on;n*=on?sizes[h]:primes[h]-1;}sums[k]+=n;subsets++;}
      let p=0;
      for(let k=0;k<=4;k++){p+=(-1)**k*sums[k];if(k%2===0)assert(p>=actual,"upper");else assert(p<=actual,"lower");gaps++;}
      assert(p===actual,"full IE");
      for(const q of primes){
        let a=0,b=0,ab=0;for(let x=1;x<q;x++){const aa=bad(q,v,x),bb=bad(q,w,x);a+=Number(aa);b+=Number(bb);ab+=Number(aa&&bb);}
        const numerator=(q-1)*ab-a*b;
        if(mod(v-w,q)!==0)assert(numerator<=0&&ab===0,"distinct covariance");
        else assert(numerator>=0,"same covariance");
        assert(numerator<=2*(q-1),"upper numerator");covChecks++;
      }
      if(v===w&&Y1===Y2){const single=mul(primes.map((q,h)=>q-1-(h<Y1?sizes[h]:0)));assert(single===actual && actual>0,"diagonal normalization E G² = units/actual");diagonal++;}
    }
  }
  return {cases,direct_unit_rows:direct,subset_terms:subsets,bonferroni_bounds:gaps,covariance_checks:covChecks,diagonal_checks:diagonal,units,values:vals,scope:"Finite exact algebra only; no test of BV or limiting theorem."};
}
console.log(JSON.stringify(verifyNearPowerMoments(),null,2));
