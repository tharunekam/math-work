'use strict';
const {approximate,grams}=require('./cutoff-350-calibration');
const {verify:entries}=require('./natural-entry-moments');
const {verify:bounds}=require('./natural-omitted-signed-quadratic');

// The trace, entry, scale and permanent inputs here are certified for orders
// 200 through 349 in natural-omitted-inputs.json. Recheck the new row condition.
function verify(first=200,last=219) {
  if(first<200 || last>349 || first>last) throw Error('unsupported profile range');
  let min=1000000n,max=0n;
  for(let n=first;n<=last;n++) {
    const a=approximate(n),N=BigInt(n),S=10n**9n,F=1000001n,G=1000000n;
    grams(a);
    const sum=a.reduce((x,y)=>x+y*y,0n);
    const centered=a.reduce((x,y,i)=>x+y*y*BigInt(2*i+1-n)**2n,0n);
    const den=4n*N**3n*S**4n;
    for(let i=0;i<n;i++) {
      const value=a[i]**2n*(sum*BigInt(2*i+1-n)**2n+centered);
      const lo=1000000n*value*G**4n/(den*F**4n)-1000000n;
      const upperDen=den*G**4n;
      const hi=(1000000n*value*F**4n+upperDen-1n)/upperDen-1000000n;
      if(lo<min)min=lo;
      if(hi>max)max=hi;
    }
  }
  if(min<161000n || max>391000n)throw Error('centered row-square interval failed');
  const moments=entries(first,last);
  return {first,last,rowMinMillionths:String(min),rowMaxMillionths:String(max),
    momentUpperBillionths:moments.upperBillionths,bounds:bounds(first,last,24)};
}
module.exports={verify};
if(require.main===module)console.log(JSON.stringify(verify(Number(process.argv[2]||200),Number(process.argv[3]||219)),null,2));
