import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {localClass,coordinates,parity,span,selmer} from '../five-mark-1-2-53/split-descent.mjs';

function twistedSelmerSweep(shape,limit){
 const base=new Set(shape.primes),bitsCache=new Map,dualCache=new Map;
 const primeDiv=Array.from({length:limit+1},()=>[]),square=new Uint8Array(limit+1);
 for(let l=2;l<=limit;l++)if(primeDiv[l].length===0){for(let d=l;d<=limit;d+=l)primeDiv[d].push(l);for(let d=l*l;d<=limit;d+=l*l)square[d]=1;}
 function squareClass(x,p){const key=x+','+p;if(!bitsCache.has(key))bitsCache.set(key,localClass(x,p));return bitsCache.get(key);}
 function localDual(l,d,roots){
  const p=BigInt(l),bits=l===2?3:2,size=l===2?8:4,key=l+':'+squareClass(BigInt(d),p);
  if(dualCache.has(key))return dualCache.get(key);
  let image=new Set([0]);
    function tryAbscissa(a,d) {
      const xs=coordinates(a,d,roots).map(x=>localClass(x,p));
      if((xs[0]^xs[1]^xs[2])!==0)return;
      const pair=xs[0]|(xs[1]<<bits);
      if(!image.has(pair)){image=span([...image,pair]);}
    }
    for(const r of roots)tryAbscissa(r,1n);
    for(let h=0,pk=1n;h<=24&&image.size<size;h++,pk*=p)
      for(let j=1;j<=64&&image.size<size;j++)
        for(const r of roots){tryAbscissa(r+pk*BigInt(j),1n);tryAbscissa(r-pk*BigInt(j),1n);}
    if(p===2n&&image.size<size)for(let a=-127;a<=127;a+=2)tryAbscissa(BigInt(a),2n);
    if(image.size!==size)throw Error('Unresolved local image at '+p);

  const duals=[];for(let m=1;m<1<<(2*bits);m++)if(![...image].some(a=>parity(m&a)))duals.push(m);
  dualCache.set(key,duals);return duals;
 }
 const hist={},ranks=[],zero=[];
 for(let d=1;d<=limit;d++)if(!square[d]){
  const primes=[...new Set([...base,...primeDiv[d]])].sort((a,b)=>a-b),labels=[-1n,...primes.map(BigInt)],N=labels.length,roots=[0n,BigInt(shape.p)*BigInt(d),BigInt(shape.q)*BigInt(d)],piv=Array(2*N).fill(0n),powers=Array.from({length:2*N},(_,i)=>1n<<BigInt(i));let rank=0;
  function insert(v){while(v){const j=v.toString(2).length-1;if(piv[j])v^=piv[j];else{piv[j]=v;rank++;break;}}}
  insert(1n);
  for(const l of primes){const p=BigInt(l),bits=l===2?3:2,cols=labels.map(x=>squareClass(x,p));
   for(const m of localDual(l,d,roots)){let row=0n;for(let j=0;j<N;j++){if(parity(m&cols[j]))row|=powers[j];if(parity(m&(cols[j]<<bits)))row|=powers[j+N];}insert(row);}
  }
  const b=2*N-rank-2;if(b<0||b>35)throw Error('Selmer dimension');hist[b]=(hist[b]||0)+1;ranks.push(b.toString(36));if(b===0)zero.push(d);
 }
 return {shape:[shape.p,shape.q],limit,count:ranks.length,hist,ranks:ranks.join(''),zeroCount:zero.length};
}
function verifyAll(data,reference,assert){
 const limit=data[0].limit,squareFree=[];
 for(let d=1;d<=limit;d++){let ok=true;for(let h=2;h*h<=d;h++)if(d%(h*h)===0){ok=false;break;}if(ok)squareFree.push(d);}
 const hist={},perParameter=Array.from(squareFree,()=>0);let independent=0;
 for(const [i,shape] of reference.entries()){
  const out=twistedSelmerSweep(shape,limit);assert.deepEqual(out,data[i]);
  for(const [j,token] of [...out.ranks].entries()){const bound=parseInt(token,36),d=squareFree[j];hist[bound]=(hist[bound]||0)+1;if(bound===0)perParameter[j]++;
   if(d<=50||j%101===0){let v=d;const primes=new Set(shape.primes);for(let l=2;l*l<=v;l++)while(v%l===0){primes.add(l);v/=l;}if(v>1)primes.add(v);
    if(primes.size+1<=15){assert.equal(selmer({p:d*shape.p,q:d*shape.q,primes:[...primes].sort((a,b)=>a-b)}).rankBound,bound);independent++;}
   }
  }
 }
 assert.equal(squareFree.length,2491);assert.equal(Object.values(hist).reduce((a,b)=>a+b,0),27401);assert.equal(hist[0],4076);assert.equal(hist[1],9343);
 assert.deepEqual(squareFree.filter((d,j)=>perParameter[j]===7),[806,871,986,2405]);assert.equal(Math.max(...perParameter),7);
 return {curveClasses:27401,zeroRank:hist[0],rankAtMostOne:hist[0]+hist[1],independent,fullTwoSelmerBounds:hist};
}
const read=n=>JSON.parse(readFileSync(new URL(n,import.meta.url),'utf8'));
console.log(JSON.stringify(verifyAll(read('bounds.json'),read('../nine-marked-quadratic-twists/twist-signs.json').shapes,assert)));
