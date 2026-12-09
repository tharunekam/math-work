function normalizeReplay(maxPrime=997){
 const primes=[],composite=new Uint8Array(maxPrime+1);for(let p=2;p<=maxPrime;p++)if(!composite[p]){primes.push(p);for(let j=p*p;j<=maxPrime;j+=p)composite[j]=1}
 const gcd=(a,b)=>b?gcd(b,a%b):a;let counts={primes:0,inputDenominators:0,orderedDivisorPairs:0,first:0,second:0,firstNontrivialGcd:0,secondNontrivialGcd:0,firstAndSecond:0};let firstEx=null,secondEx=null;
 for(const p of primes.filter(z=>z>5)){counts.primes++;for(let x=Math.floor(p/5)+1;5*x<=3*p;x++){counts.inputDenominators++;let ds=[];for(let a=1;a*a<=x;a++)if(x%a===0){ds.push(a);if(a*a!==x)ds.push(x/a)}
 for(const a of ds)for(const b of ds){counts.orderedDivisorPairs++;let f=5*x-p,c=gcd(a,b),u=a/c,v=b/c,t=x/(u*v),first=(a+b)%f===0,second=(a+p*b)%f===0;if(!Number.isInteger(t)||gcd(u,v)!==1||gcd(c,f)!==1||x!==u*t*v)throw Error("coprime normalization");if(first){counts.first++;let r=(u+v)/f,q=5*r*u*t-1;if(!Number.isInteger(r)||!(r>0&&q*v===r*p+u))throw Error('first converse');if(c>1){counts.firstNontrivialGcd++;if(!firstEx)firstEx={p,x,a,b,gcd:c,r,s:u,t,k:v,q}}}
 if(second){counts.second++;let A=v,D=t;if(!((5*A*A*D+1)%f===0&&(p+f)%(5*A*D)===0&&(u+p*A)%f===0&&p+f===5*A*D*u&&f<=2*p))throw Error('second converse');if(c>1){counts.secondNontrivialGcd++;if(!secondEx)secondEx={p,x,a,b,gcd:c,A,D,F:f,u}}}if(first&&second)counts.firstAndSecond++;}}}
 return{maxPrime,counts,firstNontrivialExample:firstEx,secondNontrivialExample:secondEx,unboundedTypeICounterexampleToSameX:{p:19,A:4,D:1,F:81,x:20}};
}
console.log(JSON.stringify(normalizeReplay(),null,2));
