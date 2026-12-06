"use strict";
function verify(limit=200000, cap=1500){
  const prime=Array(cap+1).fill(true);prime[0]=prime[1]=false;
  for(let p=2;p*p<=cap;p++)if(prime[p])for(let j=p*p;j<=cap;j+=p)prime[j]=false;
  function two(n){let v=0;while(n%2===0){v++;n/=2;}return v;}
  function pow(b,e,n){let x=1;while(e){if(e%2===1)x=x*b%n;b=b*b%n;e=Math.floor(e/2);}return x;}
  const rows=[],seen=new Uint8Array(limit+1);
  for(let v=0;v<=5;v++){
    const mod=2**Math.max(3,4*v+1),out={v,qualifyingPrimes:0,rootClasses:0,localRejections:0,uniqueRejected:0};
    for(let p=5;p<=cap;p++)if(prime[p]&&p%mod===1&&p%3===2){
      const roots=[];for(let x=1;x<p;x++)if(pow(x,4,p)===p-1)roots.push(x);
      if(roots.length!==4||pow(3,(p-1)/2,p)!==p-1)throw Error("root or character count");
      out.qualifyingPrimes++;out.rootClasses+=roots.length;
      for(const x of roots)for(let k=x;k<=limit;k+=p)if(two(k)===v){
        const e=pow(k,4,p-1);
        if(pow(3,e,p)===1)throw Error("false obstruction");
        out.localRejections++;if(!seen[k]){seen[k]=1;out.uniqueRejected++;}
      }
    }
    rows.push(out);
  }
  return {limit,primeCap:cap,rows,totalDistinctRejected:seen.reduce((a,b)=>a+b,0)};
}
module.exports={verify};
if(require.main===module)console.log(JSON.stringify(verify(),null,2));
