'use strict';
function power(a,e,n) {
  let v=1n;a=(a%n+n)%n;
  for(const bit of e.toString(2)){v=v*v%n;if(bit==='1')v=v*a%n;}
  return v;
}
function verifyY(Y) {
  let remaining=Y*Y-Y+1n, e=0;
  function term(p,v) {
    if(p%3n!==1n) throw Error('residue field');
    // For pi = omega*(Y+omega), omega maps to -Y.
    const w=(p-Y%p)%p,c=power(3n,(p-1n)/3n,p);
    if(power(w,3n,p)!==1n||w===1n)throw Error('orientation');
    let j=0;while(j<3&&power(w,BigInt(j),p)!==c)j++;
    if(j===3)throw Error('local power');
    e=(e+j*v)%3;
  }
  for(let p=2n;p*p<=remaining;p++){
    let v=0;while(remaining%p===0n){remaining/=p;v++;}
    if(v)term(p,v);
  }
  if(remaining>1n)term(remaining,1);
  const formula=Number(2n*((Y-1n)/3n)%3n);
  if(e!==formula)throw Error('supplementary law at Y='+Y);
  return e;
}
function run(limit) {
  const count=[0,0,0];
  for(let Y=1n;Y<=BigInt(limit);Y+=3n)count[verifyY(Y)]++;
  return {allYWithRemainder1Modulo3Through:limit,exponentCounts:count,checked:count.reduce((a,b)=>a+b,0)};
}
if(require.main===module)console.log(JSON.stringify(run(6000)));
