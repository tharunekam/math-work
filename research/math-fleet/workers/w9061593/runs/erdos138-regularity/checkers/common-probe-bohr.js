"use strict";
const p=5,m=4;
function check(x,why){if(!x)throw Error(why);}
function sqrt5Sign(a,b){
  if(a===0n)return b<0n?-1:b>0n?1:0;
  if(b===0n)return a<0n?-1:1;
  if((a<0n)===(b<0n))return a<0n?-1:1;
  const delta=a*a-5n*b*b;
  return (a>0n?1:-1)*(delta>0n?1:delta<0n?-1:0);
}
function directPositive(w,s){
  if(s===0)return true;
  const k=s===1||s===4?1:2,l=3-k;
  check(w[1]===w[4]&&w[2]===w[3],'physical side symmetry');
  return sqrt5Sign(2n*BigInt(w[0])-BigInt(w[k]+w[l]),BigInt(w[k]-w[l]))>=0;
}
function spectrumAtLeast(w,s,den){
  const v=w.map(BigInt),sum=v.reduce((a,b)=>a+b,0n),d=BigInt(den);
  if(s===0)return true;
  const r=[0,1,2].map(k=>v.reduce((a,b,z)=>a+b*v[(z+k)%5],0n));
  const k=s===1||s===4?1:2,l=3-k;
  return sqrt5Sign(d*d*(2n*r[0]-r[k]-r[l])-2n*sum*sum,d*d*(r[k]-r[l]))>=0;
}
const words=Array.from({length:p**m},(_,q)=>Array.from({length:m},(_,i)=>Math.floor(q/p**i)%p));
const enc=t=>t.reduce((s,x,i)=>s+x*p**i,0);
function instance(seed,j){
  let sr=seed;
  function random(){sr=(sr*1664525+1013904223)>>>0;return sr/4294967296;}
  const B=Array.from({length:p},()=>Array.from({length:p},()=>Array.from({length:p},()=>random()<0.69?1:0)));
  const w=Array.from({length:p},(_,h)=>Array.from({length:p},(_,z)=>{
    let n=0;for(let x=0;x<p;x++)for(let y=0;y<p;y++)
      n+=B[x][y][z]*B[(x+j)%p][y][z]*B[x][(y+h)%p][z]*B[(x+j)%p][(y+h)%p][z];
    return n;
  }));
  const totals=w.map(v=>v.reduce((a,b)=>a+b,0));
  if(Math.min(...totals)===0)return null;
  const good=[],actualBad=[];
  for(let h=0;h<p;h++){
    const num=totals[h],items=words.map(tuple=>{
      const weight=tuple.reduce((a,t)=>a*w[h][t],1);
      // A bounded empirical translate test g=1_{0}.
      const error=Array.from({length:p},(_,x)=>{
        const empirical=tuple.filter(t=>(x+t)%p===0).length;
        return (empirical*num-m*w[h][(p-x)%p])**2;
      }).reduce((a,b)=>a+b,0);
      return {weight,error};
    });
    const levels=Array.from(new Set(items.map(i=>i.error))).sort((a,b)=>b-a);
    let removed=0,threshold=levels[0]+1;
    for(const level of levels){
      const at=items.filter(i=>i.error===level).reduce((a,i)=>a+i.weight,0);
      if((removed+at)*128>num**m)break;
      removed+=at;threshold=level;
    }
    actualBad.push(removed);good.push(items.map(i=>i.error<threshold));
  }
  let positiveChecks=0,transferChecks=0,nonzeroTransfers=0,proper=0,near=0,best=0;
  const yTotals=Array(p).fill(0),badTotals=Array(p).fill(0);
  for(const word of words){
    const Y=Array.from({length:p},()=>Array(p).fill(0)),T=Array.from({length:p},()=>Array(p).fill(0));
    for(let x=0;x<p;x++){
      const tuple=word.map(t=>(x+t)%p),id=enc(tuple);
      for(let h=0;h<p;h++){
        Y[h][x]=tuple.reduce((a,t)=>a*w[h][t],1);
        T[h][x]=good[h][id]?Y[h][x]:0;
      }
      for(let s=0;s<p;s++){check(directPositive(Y.map(v=>v[x]),s),'raw product positivity');positiveChecks++;}
    }
    let count=0;
    for(let h=0;h<p;h++){
      const a=Y[h].reduce((x,y)=>x+y,0),b=T[h].reduce((x,y)=>x+y,0);
      yTotals[h]+=a;badTotals[h]+=a-b;
      if(a===0||8*(a-b)>a||4*a*p**(m-1)<Math.min(...totals)**m)continue;
      count++;near++;if(a>b)proper++;
      for(let s=0;s<p;s++)if(spectrumAtLeast(T[h],s,2)){
        check(spectrumAtLeast(Y[h],s,4),'transferred large mean spectrum');transferChecks++;
        if(s!==0)nonzeroTransfers++;
      }
    }
    best=Math.max(best,count);
  }
  for(let h=0;h<p;h++){
    check(yTotals[h]===p*totals[h]**m,'all common tuples exact total');
    check(badTotals[h]===p*actualBad[h],'exact shifted empirical loss');
  }
  check(best>0,'no one common tuple');
  return {positiveChecks,transferChecks,nonzeroTransfers,proper,near,best};
}
const trials=[];for(let t=0;t<8;t++)for(let j=1;j<=2;j++){const r=instance(81223*t+17,j);if(r)trials.push(r);}
const names=['positiveChecks','transferChecks','nonzeroTransfers','proper','near'];
const sums=Object.fromEntries(names.map(key=>[key,trials.reduce((n,r)=>n+r[key],0)]));
check(sums.nonzeroTransfers>0&&sums.proper>0,'vacuous examples');
function bin(n,k){let b=1n;for(let j=1n;j<=BigInt(k);j++)b=b*(BigInt(n)+1n-j)/j;return b;}
check(2n*bin(16,10)>bin(16,8),'new genuine second harmonic');
const receipt={trials:trials.length,commonProbes:p**m,...sums,leastBestSimultaneousRows:Math.min(...trials.map(r=>r.best)),
  fejerSecondToConstant:[bin(16,10).toString(),bin(16,8).toString()],allChecksPassed:true};
if(typeof module!=='undefined')console.log(JSON.stringify(receipt,null,2));
