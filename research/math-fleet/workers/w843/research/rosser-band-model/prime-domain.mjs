export function replay(){
  const limit=32768, prime=new Uint8Array(limit+1).fill(1);
  prime[0]=prime[1]=0;
  for(let p=2;p*p<=limit;p++)if(prime[p])for(let n=p*p;n<=limit;n+=p)prime[n]=0;
  const endpoints=[0,1,2,3,7,8,15,16,17,31,32,33,127,128,129,511,512,513,1023,1024,1025,4095,4096,4097,32767,32768];
  const rows=[];let checks=0,nonempty=0,assignments=0;
  for(let b=1;b<=16;b++)for(const x of endpoints){
    const labels=new Map(), floor=2n**BigInt(3*b), ceiling=2n**BigInt(512*b);
    for(let j=3;j<=511;j++){
      const lo=2n**BigInt(j*b),hi=2n**BigInt((j+1)*b);
      if(lo>=BigInt(x))break;
      for(let p=Number(lo)+1;p<=Math.min(x,Number(hi));p++)if(prime[p]){
        if(labels.has(p)||!(lo<BigInt(p)&&BigInt(p)<=hi))throw Error('duplicate or incorrect boundary');
        labels.set(p,j+1);
      }
    }
    for(let p=0;p<=limit;p++){
      const expected=Boolean(prime[p])&&BigInt(p)>floor&&p<=x&&BigInt(p)<=ceiling;
      if(labels.has(p)!==expected)throw Error('incorrect domain');
      checks++;
    }
    if(labels.size)nonempty++;assignments+=labels.size;
    rows.push([b,x,labels.size,[...labels].slice(-1)]);
  }
  return {cutoffs:endpoints.length,widths:16,checks,nonempty,assignments,rows};
}
import { createHash } from 'node:crypto';
const {rows,...summary}=replay();
console.log(JSON.stringify({...summary,row_sha256:createHash('sha256').update(JSON.stringify(rows)).digest('hex')}));
