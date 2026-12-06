export function allPeriods(models){
  const memo={}; const fib=(n,p)=>{let a=0n,b=1n;for(const bit of n.toString(2)){const c=a*((2n*b-a+p)%p)%p,d=(a*a+b*b)%p;if(bit==="0"){a=c;b=d}else{a=d;b=(c+d)%p}}return [a,b]};
  for(const [m,model] of Object.entries(models.cases))for(const key of model.ps){if(key in memo){if(6*Number(m)%memo[key])throw Error("period catalog mismatch");continue}const p=BigInt(key);let n=6*Number(m),z=n;const good=k=>{const [a,b]=fib(k,p);return a===0n&&b===1n};if(!good(n))throw Error("period bound "+p);const fs=[];for(let q=2;q*q<=z;q++)if(z%q===0){fs.push(q);while(z%q===0)z/=q}if(z>1)fs.push(z);for(const q of fs)while(n%q===0&&good(n/q))n/=q;memo[key]=n;}
  return memo;
}
