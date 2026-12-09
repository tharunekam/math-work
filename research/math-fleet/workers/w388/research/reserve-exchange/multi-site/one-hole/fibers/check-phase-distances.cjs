function wheelDistances(primes,J){
  const P=primes.reduce((a,b)=>a*b,1),k=primes.length,phases=[],divisors=[],prod=2**k;
  for(let t=0;t<P;t++){
    let cnt=0;for(let j=0;j<J;j++)if(primes.every(p=>(j+t)%p!==0))cnt++;
    phases.push(cnt);
  }
  const r=Math.min(...phases);
  if(!r)return null;
  const opt=phases.map((c,t)=>c===r?t:-1).filter(x=>x>=0);
  const pop=x=>{let c=0;while(x){x&=x-1;c++}return c};
  function fall(n,h){let p=1;for(let i=0;i<h;i++)p*=n-i;return p;}
  function der(h){let z=0;for(let M=0;M<(1<<h);M++){let j=pop(M);z+=(j%2?-1:1)*fall(r+h-j,h-j)}return z;}
  const rhs=Array(k+1).fill(0),local=rhs.slice(),actual=rhs.slice();
  for(let H=0;H<prod;H++){
    const small=primes.filter((_,i)=>!(H&(1<<i))),M=small.reduce((a,b)=>a*b,1),h=pop(H);let tight=0;
    for(let t=0;t<M;t++){let stock=0;for(let z=0;z<J;z++)if(small.every(p=>(z+t)%p!==0))stock++;if(stock===r+h)tight++}
    rhs[h]+=tight*fall(r+h,h)*der(h);
  }
  for(const t of opt){
    const priv=Array(k).fill(0),joint=[];
    for(let z=0;z<J;z++){let owner=0;primes.forEach((p,i)=>{if((z+t)%p===0)owner|=1<<i});
      if(pop(owner)===1)priv[Math.log2(owner)]++;else if(owner)joint.push(owner);
    }
    for(let H=0;H<prod;H++){
      if(priv.some((n,i)=>(H&(1<<i))&&n!==1)||joint.some(O=>(O&H)===O))continue;
      local[pop(H)]+=der(pop(H));
    }
    for(const u of opt)actual[primes.reduce((h,p)=>h+((u-t)%p!==0),0)]++;
  }
  if(rhs.some((n,h)=>n!==local[h]||n>actual[h])||(r===1&&rhs[1]!==actual[1]))throw Error('distance formula');
  return{P,J,r,opt:opt.length,exact_pairs:actual,certified_pairs:rhs};
}
const tests=[[[2,3],[3,4,5,7,8,10]],[[2,3,5],Array.from({length:30},(_,i)=>i+1)],[[2,3,5,7],Array.from({length:60},(_,i)=>i+1)],[[2,3,5,7,11],[14,15,16,17,18,19,20,21,22,23,24,25,26,29,30,31,40,44]]];
const out=[];for(const [P,js] of tests)for(const J of js){const result=wheelDistances(P,J);if(result)out.push(result)}
if(out.length!==99)throw Error("missing test");
console.log(JSON.stringify(out));
