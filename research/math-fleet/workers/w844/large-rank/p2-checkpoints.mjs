// Exact numerical input for H1P2E.blockE, credited to @tushargupta-hy (#188865).
// Output columns are completed segments, rough odd count, sum of 1 + pi(x / p), and number of terms.
function generate(x,Y) {
  const S=262144, K=Math.floor(Math.sqrt(x))+1;
  if (!((Y-1)**3<=x && x<Y**3)) throw Error("invalid Y");
  const segments=Math.floor(Math.floor((Math.floor(x/Y)+1)/2)/S)+1;
  const sieve=new Uint8Array(K+1).fill(1); sieve[0]=sieve[1]=0;
  for(let p=2;p*p<=K;p++) if(sieve[p]) for(let n=p*p;n<=K;n+=p)sieve[n]=0;
  const operands=[], base=[];
  for(let p=K-1;p>=Y;p--)if(sieve[p])operands.push(p);
  for(let p=3;p<=Math.max(Y,Math.floor(Math.sqrt(2*segments*S)));p+=2)if(sieve[p])base.push(p);
  const comp=new Uint8Array(S),removed=new Uint8Array(S),prefix=new Uint32Array(S+1);
  let done=0,rough=0,primeSum=0,primeCount=1;
  const rows=[[0,0,0,0]];
  for(let s=0;s<segments;s++){
    comp.fill(0);removed.fill(0);
    const offset=s*S,lo=2*offset+1,hi=lo+2*S;
    if(s===0)comp[0]=1;
    for(const p of base){
      let first=Math.ceil(lo/p)*p;
      if(first%2===0)first+=p;
      if(p<Y)for(let i=(first-lo)/2;i<S;i+=p)removed[i]=1;
      if(p*p<hi)for(let i=(Math.max(first,p*p)-lo)/2;i<S;i+=p)comp[i]=1;
    }
    for(let i=0;i<S;i++){prefix[i+1]=prefix[i]+1-comp[i];rough+=1-removed[i];}
    while(done<operands.length){
      const half=Math.floor((Math.floor(x/operands[done])+1)/2);
      if(half>=offset+S)break;
      if(half<offset)throw Error("out of order query");
      primeSum+=1+primeCount+prefix[half-offset]; done++;
    }
    primeCount+=prefix[S];
    rows.push([s+1,rough,primeSum,done]);
  }
  if(done!==operands.length)throw Error("unconsumed queries");
  return rows;
}
const x=Number(process.argv[2]),Y=Number(process.argv[3]);
console.log(generate(x,Y).map(row=>row.join(" ")).join("\n"));
