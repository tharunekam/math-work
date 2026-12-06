"use strict";
const {signRows,product}=require("./frozen-raw-search");

// For n<2(B+1) every missing sign occurs linearly. Reject if its total
// available amplitude is too small in a single prescribed coordinate.
function passes(words,B,target) {
  const H=target.length-1,max=H-B-1;
  if(max<0||max>B)throw Error("outside the affine interval");
  const a=signRows(words,B),p=product(a,H),mass=new Int32Array(H+1);
  for(let k=1;k<=9;++k){
    const q=new Int32Array(max+1),cumulative=new Int32Array(max+1);
    const first=Math.ceil((B+1)/k)*k;
    for(let i=0;i<=max;++i){
      let v=target[i];
      for(let j=1;j*k<=i;++j)v-=a[k-1][j]*q[i-k*j];
      q[i]=v;
      cumulative[i]=Math.abs(v)+(i>=k?cumulative[i-k]:0);
      if(first+i<=H)mass[first+i]+=cumulative[i];
    }
  }
  for(let n=B+1;n<=H;++n)if(Math.abs(p[n]-target[n])>mass[n])return false;
  return true;
}
module.exports={passes};