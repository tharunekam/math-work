"use strict";
function periodRow(k,T){
  const a=new Uint8Array(T+1);a[0]=1;
  for(let w=1;w<=k;w++) for(let n=w;n<=T;n++) a[n]^=a[n-w];
  const d=new Uint8Array(T+1);d[0]=1;
  for(let w=1;w<=k;w++)for(let n=T;n>=w;n--)d[n]^=d[n-w];
  let max=k*(k+1)/2;
  const rest=new Uint8Array(T+1);rest[0]=rest[T]=1;
  for(let n=T;n>=max;n--)if(rest[n])for(let i=0;i<=max;i++)rest[n-max+i]^=d[i];
  if(rest.some(x=>x))throw Error("not periodic");
  const aT=a.slice(0,T);const first={};
  for(let p of [2,3,5,7]){let n=0;while(n<T&&aT[n]===aT[(n+T/p)%T])n++;if(n===T)throw Error("short period");first[p]=n;}
  return {period:T,ones:aT.reduce((s,v)=>s+v,0),primedivisor_shift_witness:first,p1:a[1],half_period_plus_one:a[T/2+1]};
}
const rows=[periodRow(8,3360),periodRow(9,10080)];
if(rows[0].ones!==1680||rows[1].ones!==4860||rows[0].p1!==rows[0].half_period_plus_one)throw Error("wrong obstruction");
console.log(JSON.stringify(rows,null,2));
