"use strict";
// Exact path-distance permanent and arbitrary row/column deletion minors.
function permanent(n, removedRows=[], removedColumns=[]) {
  const rowOmit=new Set(removedRows),colOmit=new Set(removedColumns);
  if(rowOmit.size!==removedRows.length||colOmit.size!==removedColumns.length||
     removedRows.length!==removedColumns.length||[...removedRows,...removedColumns].some(i=>!Number.isInteger(i)||i<0||i>=n)) throw Error("invalid deletion");
  // State records counts of unmatched rows, and counts of first-color row and column slots.
  // The number of unmatched columns follows from the number of processed vertices.
  const base=n+2, encode=(r,a,b)=>(r*base+a)*base+b;
  let current=new Map([[0,1n]]),balance=0,rowsLeft=n-rowOmit.size,colsLeft=n-colOmit.size;
  function step(pos,row) {
    if(row)rowsLeft--;else colsLeft--;
    const next=new Map(),newBalance=balance+(row?1:-1),x=BigInt(pos);
    function push(r,a,b,z){
      if(z===0n||r>colsLeft||r-newBalance>rowsLeft)return;
      const key=encode(r,a,b);next.set(key,(next.get(key)||0n)+z);
    }
    for(const [key,z] of current){
      if(z===0n)continue;
      const b=key%base,tmp=(key-b)/base,a=tmp%base,r=(tmp-a)/base,c=r-balance;
      if(row){
        // Open a new row slot or use one of the previously unmatched columns.
        push(r+1,a+1,b,z);push(r+1,a,b,-x*z);
        if(b)push(r,a,b-1,BigInt(b)*x*z);
        if(c>b)push(r,a,b,BigInt(c-b)*z);
      } else {
        push(r,a,b+1,z);push(r,a,b,-x*z);
        if(a)push(r-1,a-1,b,BigInt(a)*x*z);
        if(r>a)push(r-1,a,b,BigInt(r-a)*z);
      }
    }
    current=next;balance=newBalance;
  }
  for(let pos=0;pos<n;pos++){if(!rowOmit.has(pos))step(pos,true);if(!colOmit.has(pos))step(pos,false);}
  return current.get(0)||0n;
}
function direct(n,rs=[],cs=[]){
  const rows=Array.from({length:n},(_,k)=>k).filter(i=>!rs.includes(i));
  const cols=Array.from({length:n},(_,k)=>k).filter(i=>!cs.includes(i));
  const a=Array(2**rows.length).fill(0n);a[0]=1n;
  for(let mask=1;mask<a.length;mask++){let size=0;for(let t=mask;t;t&=t-1)size++;
    for(let t=mask;t;t&=t-1){const bit=t&-t,j=31-Math.clz32(bit);a[mask]+=a[mask^bit]*BigInt(Math.abs(rows[size-1]-cols[j]));}}
  return a[a.length-1];
}
function verify(){
  let checks=0;function test(n,r=[],c=[]){const v=permanent(n,r,c);if(v!==direct(n,r,c))throw Error(JSON.stringify({n,r,c}));checks++;}
  for(let n=0;n<=11;n++){test(n);for(let i=0;i<n;i++)for(let j=0;j<n;j++)test(n,[i],[j]);}
  for(let n=2;n<=8;n++)for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)test(n,[i,j],[a,b]);
  return {comparisons:checks};
}
module.exports={permanent,verify};
if(require.main===module)console.log(JSON.stringify(process.argv.length>2?{n:Number(process.argv[2]),permanent:String(permanent(Number(process.argv[2])))}:verify()));
