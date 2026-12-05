"use strict";
function twoPrimeAudit() {
  const primes=[3,5,7,11,13,17,19,23,29,31];
  function orbit(p,h,squared) {
    let x=0,y=1;
    for(let i=0;i<h;i++) [x,y]=[y,(x+y)%p];
    const a=x,b=y,values=[];
    do {
      values.push(squared ? x*x%p : x);
      for(let j=0;j<6;j++) [x,y]=[y,(x+y)%p];
    } while((x!==a||y!==b) && !(squared && x===(p-a)%p && y===(p-b)%p));
    return values;
  }
  function gcd(a,b) { while(b) [a,b]=[b,a%b]; return a; }
  let configurations=0,full=0,maxRun=0,worst=null;
  for(let j=1;j<primes.length;j++) for(let i=0;i<j;i++) {
    const p=primes[i],q=primes[j];
    for(let h=0;h<6;h++) for(let e=0;e<2;e++) {
      const A=orbit(p,h,e),B=orbit(q,h,e),D=A.length*B.length/gcd(A.length,B.length);
      for(let c=0;c<p;c++) for(let d=0;d<q;d++) {
        configurations++;
        let seed=-1;
        for(let x=0;x<D;x++) if(A[x%A.length]!==c && B[x%B.length]!==d) {seed=x;break;}
        if(seed<0){full++;continue;}
        let run=0;
        for(let k=1;k<=D;k++) {
          const x=seed+k;
          run=A[x%A.length]===c || B[x%B.length]===d ? run+1 : 0;
          if(run>maxRun){maxRun=run;worst={p,q,h,squared:Boolean(e),c,d};}
          if(run>=9) throw Error("translated gap bound");
        }
      }
    }
  }
  return {primes,configurations,full,nonfull:configurations-full,longest_consecutive_covered_run:maxRun,worst};
}
if (typeof module!=="undefined") console.log(JSON.stringify(twoPrimeAudit()));
