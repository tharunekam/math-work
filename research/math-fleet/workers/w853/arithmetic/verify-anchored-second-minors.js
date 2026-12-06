'use strict';
const {anchored}=require('./anchored-second-minors');
function direct(n,rs=[],cs=[]){
  const rows=Array.from({length:n},(_,k)=>k).filter(i=>!rs.includes(i));
  const cols=Array.from({length:n},(_,k)=>k).filter(i=>!cs.includes(i));
  const a=Array(2**rows.length).fill(0n);a[0]=1n;
  for(let mask=1;mask<a.length;mask++){let size=0;for(let t=mask;t;t&=t-1)size++;
    for(let t=mask;t;t&=t-1){const bit=t&-t,j=31-Math.clz32(bit);a[mask]+=a[mask^bit]*BigInt(Math.abs(rows[size-1]-cols[j]));}}
  return a[a.length-1];
}

let first=0,second=0;for(let n=2;n<=8;n++)for(let i=0;i<n;i++)for(let j=0;j<n;j++){
 const {P,C}=anchored(n,i,j);if(P!==direct(n,[i],[j]))throw Error('base mismatch');first++;
 for(let k=0;k<n;k++)for(let l=0;l<n;l++)if(k!==i&&l!==j){
   if(C[k][l]!==direct(n,[i,k],[j,l]))throw Error('second minor mismatch');second++;
 }}
console.log(JSON.stringify({first,second},null,2));
