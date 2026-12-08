/** Check both directions and bounds on every positive divisor of sp+1 for the sampled p,s. */
export function verify(maxP=1001){
 let first=0,second=0,reduced=0,divisorPairs=0,either=0,largeWitness=0;
 const top=2*maxP*maxP+4*maxP+1,spf=new Uint32Array(top+1);
 for(let i=2;i*i<=top;i++)if(!spf[i])for(let j=i*i;j<=top;j+=i)if(!spf[j])spf[j]=i;
 function allDivisors(n){
  let a=[1];while(n>1){const q=spf[n]||n,prev=a.slice();let f=1;
   do{n/=q;f*=q;for(const d of prev)a.push(f*d)}while(n%q===0);
  }return a;
 }
 for(let p=1;p<=maxP;p+=5)for(let s=1;s<=2*p+4;s++)for(const d of allDivisors(s*p+1)){
  ++divisorPairs;const q=(s*p+1)/d;
  const u=(d+1)%(5*s)===0,w=(p+d)%(5*s)===0;
  if(u){
   const v=(d+1)/(5*s),F=(q+1)/s;
   if(!Number.isSafeInteger(F)||F%5!==4||p+F!==5*q*v||q+1!==s*F||
     p+5*v!==F*d||3*d>p+1||5*s>2*p+1||d!==5*s*v-1)throw Error('complement');
   ++first;
  }
  if(w){
   const v=(p+d)/(5*s),S=Math.min(s,q),Q=Math.max(s,q),D=5*S*v-p;
   if(p*(s+q)+1!==5*q*s*v||D<=0||(S*p+1)%D|| (p+D)%(5*S) ||
      5*S>2*p+1||D>p+1||(5*v*s-p)*(5*v*q-p)!==p*p+5*v)throw Error('symmetric');
   if(s!==S)++reduced;
   if(d>p+1||5*s>2*p+1)++largeWitness;
   ++second;
  }
  if(u||w)++either;
 }
 return {maxP,maxS:'2p+4',divisorPairs,first,second,either,swapped:reduced,originalOutsideLinearWindow:largeWitness};
}

console.log(JSON.stringify(verify(),null,2));
