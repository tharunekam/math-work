// Exact integer replay of the finite divisor extraction and root count lemma.
const assert=(x,m)=>{if(!x)throw Error(m)};
function primes(n){let s=Array(n+1).fill(true);s[0]=s[1]=false;for(let i=2;i*i<=n;i++)if(s[i])for(let j=i*i;j<=n;j+=i)s[j]=false;return s.flatMap((x,i)=>x?[i]:[])}
function gcd(a,b){while(b){let r=a%b;a=b;b=r}return Math.abs(a)}
function smooth(n,ps){let v=1;for(let p of ps)while(n%p===0){n/=p;v*=p}return v}
function smoothDivisors(U,ps){let a=[[1,0]];for(let p of ps){let old=a.slice();for(let [u,w] of old)for(let v=u*p;v<=U;v*=p)a.push([v,w+1])}return a}
let receipt={cases:0,primeResiduals:0,modularResidues:0,rootBounds:0,selectedDivisorChecks:0,exceptionalMembershipChecks:0,privateFactorChecks:0,maxRootRatioNumerator:0,maxRootRatioDenominator:1};
for(let X of [101,251,503,1009])for(let B of [5,12,24])for(let [z,R] of [[7,10],[13,30],[23,100],[31,50]]){
 let ps=primes(z),ms=primes(2*X).filter(m=>m>X),U=z*R,ds=smoothDivisors(U,ps).filter(([u])=>u>R);
 assert(new Set(ds.map(x=>x[0])).size===ds.length,"duplicate smooth divisor");
 receipt.cases++;
 for(let d=-B;d<=B;d++)if(d){
   let byResidue=new Set(),byDirect=new Set(),selected=new Set();
   for(let [u,k] of ds)if(gcd(u,d)===1){
      let roots=[];for(let r=0;r<u;r++){receipt.modularResidues++;if((r*r-d)%u===0)roots.push(r)}
      let cap=2*2**k;assert(roots.length<=cap,"modular root bound");receipt.rootBounds++;
      if(roots.length*receipt.maxRootRatioDenominator>cap*receipt.maxRootRatioNumerator){receipt.maxRootRatioNumerator=roots.length;receipt.maxRootRatioDenominator=cap;}
      let rs=new Set(roots);for(let m of ms)if(rs.has(m%u))byResidue.add(m)
   }
   for(let m of ms){let n=m*m-d,v=smooth(n,ps);receipt.primeResiduals++;
     if(v>R){byDirect.add(m);let u=1,t=v;
       for(let p of ps){while(t%p===0&&u<=R){u*=p;t/=p;}if(u>R)break;}
       assert(u>R&&u<=R*z&&n%u===0&&gcd(u,d)===1,"extraction");selected.add(m);receipt.selectedDivisorChecks++;
     }
   }
   for(let m of ms){assert(byResidue.has(m)===byDirect.has(m)&&selected.has(m)===byDirect.has(m),"membership mismatch");receipt.exceptionalMembershipChecks++;}
 }
 for(let m of ms){let seen=new Set(),qps=primes(Math.floor(Math.sqrt(m*m+B)));for(let d=-B;d<=B;d++)if(d){
    let n=m*m-d;for(let q of qps){if(q*q>n)break;if(n%q===0){while(n%q===0)n/=q;if(q>Math.max(z,2*B)){assert(!seen.has(q),"shared large prime");seen.add(q);receipt.privateFactorChecks++}}}
    if(n>Math.max(z,2*B)){assert(!seen.has(n),"shared remaining prime");seen.add(n);receipt.privateFactorChecks++}
 }}
}
console.log(JSON.stringify(receipt,null,2));
