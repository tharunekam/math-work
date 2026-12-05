"use strict";

// Every trial point is strictly greater than its prefix. The zero anchor
// converts any old-pair versus new-pair collision to a triple collision.
function rank16BitSearch(seed, initialP, initialQ) {
  const N=16, max=3000, words=Math.ceil((3*max+1)/32)+2;
  const row=new Int32Array(N), pairs=Array.from({length:N+1},()=>new Int32Array(136));
  const triples=Array.from({length:N+1},()=>new Uint32Array(words));
  const blocked=Array.from({length:N},()=>new Uint32Array(Math.ceil((max+1)/32)+2));
  const caps=new Int32Array(N), cube=Array.from({length:N},(_,i)=>(i+1)**3);
  const byDepth=new Float64Array(N+1);
  let p=initialP,q=initialQ,best=null;
  const reset=()=>{for(let i=0;i<N;i++)caps[i]=Math.floor((p*cube[i]-1)/q);};
  const gcd=(a,b)=>b?gcd(b,a%b):a;
  reset();if(caps[N-1]>max||seed.length!==5||seed[0]!==0)throw Error("bad requested range");
  function visit(k,num,den) {
    byDepth[k]++;
    if(k===N){
      if(num*q<p*den){
        let d=gcd(num,den);p=num/d;q=den/d;best=Array.from(row);reset();
      }
      return;
    }
    let lo=k?row[k-1]+1:0,hi=caps[k];
    if(k<5){lo=Math.max(lo,seed[k]);hi=Math.min(hi,seed[k]);}
    if(lo>hi)return;
    const first=lo>>>5,last=hi>>>5,t=triples[k],ls=pairs[k],buf=blocked[k];
    const count=k*(k+1)/2,top=k?3*row[k-1]:0;
    buf.fill(0,first,last+1);
    for(let j=0;j<count;j++){
      const ab=ls[j],shift=ab&31,ws=ab>>>5,stop=Math.min(last,Math.floor((top-ab)/32));
      if(shift){for(let w=first;w<=stop;w++)buf[w]|=(t[w+ws]>>>shift)|(t[w+ws+1]<<(32-shift));}
      else{for(let w=first;w<=stop;w++)buf[w]|=t[w+ws];}
    }
    for(let w=first;w<=last;w++){
      let avail=(~buf[w])>>>0;
      if(w===first)avail=(avail&(-1<<(lo&31)))>>>0;
      if(w===last&&(hi&31)!==31)avail=(avail&((1<<((hi&31)+1))-1))>>>0;
      while(avail){
        const bit=avail&-avail,x=32*w+31-Math.clz32(bit);
        avail=(avail&(avail-1))>>>0;
        let n=num,d=den;
        if(num*cube[k]<x*den){n=x;d=cube[k];}
        if(n*q>=p*d)continue;
        let okay=true;
        for(let j=0;j<k;j++){const s=2*x+row[j];if((t[s>>>5]>>>(s&31))&1){okay=false;break;}}
        if(!okay)continue;
        row[k]=x;
        const nt=triples[k+1],np=pairs[k+1];nt.set(t);np.set(ls.subarray(0,count));
        for(let j=0;j<count;j++){const s=x+ls[j];nt[s>>>5]|=1<<(s&31);}
        for(let j=0;j<k;j++){const s=2*x+row[j];nt[s>>>5]|=1<<(s&31);}
        const three=3*x;nt[three>>>5]|=1<<(three&31);
        for(let j=0;j<=k;j++)np[count+j]=x+row[j];
        visit(k+1,n,d);
      }
    }
  }
  visit(0,0,1);
  return {seed,initial:[initialP,initialQ],visited:byDepth.reduce((a,b)=>a+b,0),by_depth:Array.from(byDepth),best_price:[p,q],best};
}

if (require.main === module) {
  const [seed, p, q] = process.argv.slice(2);
  if (!seed || !p || !q) throw Error("usage: node depth16_typed_search.js 0,3,13,17,67 395 576");
  const r = rank16BitSearch(seed.split(",").map(Number),Number(p),Number(q));
  console.log(JSON.stringify(r));
}

module.exports = {rank16BitSearch};
