'use strict';
const {allFirstMinors}=require('./all-first-minors');
function direct(n,rs=[],cs=[]){
  const rows=Array.from({length:n},(_,k)=>k).filter(i=>!rs.includes(i));
  const cols=Array.from({length:n},(_,k)=>k).filter(i=>!cs.includes(i));
  const a=Array(2**rows.length).fill(0n);a[0]=1n;
  for(let mask=1;mask<a.length;mask++){let size=0;for(let t=mask;t;t&=t-1)size++;
    for(let t=mask;t;t&=t-1){const bit=t&-t,j=31-Math.clz32(bit);a[mask]+=a[mask^bit]*BigInt(Math.abs(rows[size-1]-cols[j]));}}
  return a[a.length-1];
}

const rows=[];
for(let n=1;n<=13;n++) {
  const {P,C}=allFirstMinors(n);
  if(P!==direct(n))throw Error('full permanent');
  for(let i=0;i<n;i++)for(let j=0;j<n;j++)if(C[i][j]!==direct(n,[i],[j]))throw Error('first minor');
  rows.push({order:n,individualMinorChecks:n*n,permanent:String(P)});
}
console.log(JSON.stringify(rows,null,2));
