export function replay(){
  let factorial=1n;const byOrder=[];
  for(let n=0;n<=243;n++){
    if(n)factorial*=BigInt(n);
    if(n>=5&&(n-5)%2===0){const k=(n-5)/2;
      const lhs=5n*4n**BigInt(n)*72n*64n**BigInt(k),rhs=5n**BigInt(n)*factorial;
      if(lhs>rhs)throw Error('factorial moment');
      byOrder.push([k,n,String(lhs),String(rhs)]);
    }
  }
  const levels=[];
  for(let m=0;m<180;m++){
    let charge=0n;for(let j=0;j<m;j++)charge+=BigInt(4+2*Math.floor(j/2))*2n**BigInt(m-j);
    if(3n*charge+3n*2n**BigInt(m)>31n*2n**BigInt(m))throw Error('low grid modulus');
    levels.push([m,String(charge)]);
  }
  if(647n**64n<2n*640n**64n)throw Error('logarithm witness');
  if(128n*32n>4536n)throw Error('relative envelope');
  let consumed=0n;
  for(let j=0;j<120;j++){const k=Math.floor(j/2),l=Math.floor((j+1)/2);
    const current=(j%2===0?128n:65n)*64n**BigInt(l-k),after=j%2===0?65n:128n,term=63n*64n**BigInt(l-k);
    if(current!==after+term)throw Error('telescope');consumed++;
  }
  if(32n*33554432n-32n*30358820n-33554432n-25214538n<33554432n)throw Error('Horner compensation');
  return {factorial_cases:byOrder.length,modulus_cases:levels.length,telescopes:Number(consumed),byOrder,levels};
}
import {createHash} from 'node:crypto';
const {byOrder,levels,...summary}=replay();
const sha=(v)=>createHash('sha256').update(JSON.stringify(v)).digest('hex');
console.log(JSON.stringify({...summary,factorial_rows_sha256:sha(byOrder),modulus_rows_sha256:sha(levels)}));
