// Deterministic height and column recovery, including actual overflows in intermediate slots.
const spans = [1,2,3,4,5,7,8,9,15,16,17,31,32,33,63,64,65,127,128,129,255,256,257];
const n=Math.max(...spans), q=Array.from({length:n},(_,j)=>2+((17*j+3)%19));
const log=j=>Math.log2(j+1), marked=j=>Number.isInteger(log(j));
const bit=(x,t)=>Math.floor(x/(2**t))%2;
const r=q.map((m,j)=>BigInt(2*m*(marked(j)?2:1)));
const P=[1n];for(let j=0;j<n;j++)P.push(P[j]*r[j]);
let state=5220137;
function rand(){state=(Math.imul(state,1664525)+1013904223)>>>0;return state;}
function word(h,mode){
  let v=0n;const digits=[];
  for(let j=0;j<h;j++){
    const u=mode===0?1:mode===1?q[j]-1:1+(rand()%(q[j]-1));
    digits.push(u);
    const t=marked(j)?bit(h-1,log(j)):0;
    v+=P[j]*BigInt(u+2*q[j]*t);
  }
  return {h,digits,v};
}
const words=spans.flatMap(h=>[0,1,2,3].map(mode=>word(h,mode)));
let pairs=0,carrying=0,removedDigits=0;
for(let i=0;i<words.length;i++)for(let k=i;k<words.length;k++){
  const a=words[i],b=words[k],s=a.v+b.v,H=P.findIndex(x=>x>s);
  if(H!==Math.max(a.h,b.h))throw Error("maximum height");
  let residual=s;
  for(let j=0;j<H;j++)if(marked(j))residual-=BigInt(2*q[j]*bit(H-1,log(j)))*P[j];
  let low=1,carry=0,didCarry=false;
  for(let j=0;j<H;j++){
    const d=Number(residual%r[j]);residual/=r[j];
    const col=(a.digits[j]||0)+(b.digits[j]||0);
    if(d%(2*q[j])!==col)throw Error("payload mismatch");
    if(marked(j))low+=Math.floor(d/(2*q[j]))*2**log(j);
    const ta=j<a.h&&marked(j)?bit(a.h-1,log(j)):0,tb=j<b.h&&marked(j)?bit(b.h-1,log(j)):0;
    carry=Math.floor((col+2*q[j]*(ta+tb)+carry)/Number(r[j]));
    if(carry)didCarry=true;
    removedDigits++;
  }
  if(carry||residual!==0n||low!==Math.min(a.h,b.h)) throw Error("other height");
  pairs++;if(didCarry)carrying++;
}
const result={heights:spans,words:words.length,pairs,pairsWithInternalCarries:carrying,recoveredPayloadColumns:removedDigits};
console.log(JSON.stringify(result,null,2));
