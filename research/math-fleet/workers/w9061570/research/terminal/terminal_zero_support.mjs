// Run with: node terminal_zero_support.mjs
// A strict lower gain inequality plus powers of 10, using integer arithmetic.
export function supportTable(maxT=6) {
  if(!Number.isInteger(maxT)||maxT<1||maxT>6)throw Error("supported range is 1..6");
  const hi=[0,100,2000,40000,1000000,10000000,100000000][maxT];
  const oddComposite=new Uint8Array((hi>>1)+1);
  for(let p=3;p*p<=hi;p+=2)if(!oddComposite[p>>1])
    for(let k=p*p;k<=hi;k+=2*p)oddComposite[k>>1]=1;
  const pn=new Int32Array([0,30,500,5000,80000,670000,6000000][maxT]);
  const powers=Array.from({length:9},(_,i)=>10**i);
  const counts=Array(9).fill(0);
  let size=1;pn[0]=2;
  for(let n=3;n<=hi;n+=2)if(!oddComposite[n>>1]){
    if(size>=pn.length)throw Error("prime array cap");pn[size++]=n;
  }
  for(let k=1;k<powers.length;k++){
    let lo=0,h=size;while(lo<h){const m=(lo+h)>>1;if(pn[m]<powers[k])lo=m+1;else h=m;}counts[k]=lo;
  }
  const rows=[];
  for(let t=1;t<=maxT;t++){
    const B=10**t,repeated=t>=2?3:1;
    let rank=B+2,steps=[];
    while(true){
      if(rank>size)throw Error("sieve too short");
      const q=pn[rank-1],delta=(BigInt(q)**64n).toString().length-1;
      const E=Math.floor(delta*(B-2)/64),s=Math.max(0,Math.ceil((E-t-6)/2));
      const next=Math.max(rank,s+repeated);
      steps.push({rank,q,delta,E,s});
      if(next===rank)break;rank=next;
    }
    let digitSum=rank;for(let k=1;10**k<=pn[rank-1];k++)digitSum+=rank-counts[k];
    rows.push({t,B,min_support:rank,min_largest_prime:pn[rank-1],min_prime_digits:digitSum,
      min_digits:digitSum+rank+t,iterations:steps});
  }
  return rows;
}
if(import.meta.url===new URL(process.argv[1],"file:").href)
  console.log(JSON.stringify(supportTable(Number(process.argv[2]||6)),null,2));
