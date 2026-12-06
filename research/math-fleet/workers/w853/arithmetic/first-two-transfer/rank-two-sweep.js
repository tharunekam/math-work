"use strict";
// Permanent of the path distance matrix, optionally with bands 1 and 2 exchanged.
// Across the current site, j-i is the sum of (-i) times 1 and 1 times j.
// Future special row/column endpoints are reserved for the signed band corrections.
function sweep(limit,swapped=true) {
  if(!Number.isInteger(limit)||limit<2||limit>240)throw Error("dimension");
  const stride=limit+2,base=stride**3;
  const small=Array.from({length:(limit+2)**2+1},(_,i)=>BigInt(i));
  const pop=[0,1,1,2,1,2,2,3];
  let dp=new Map([[0,1n]]);const answers=["1"];
  function put(map,key,val) {
    if(val===0n)return;
    map.set(key,(map.get(key)||0n)+val);
  }
  for(let i=0;i<limit;i++) {
    const rem=limit-i,mid=new Map(),end=new Map();
    for(const [key,value] of dp) {
      if(value===0n)continue;
      const block=Math.floor(key/base),R=block>>3,C=block&7;
      const remKey=key-block*base,k=Math.floor(remKey/(stride*stride)),r=Math.floor(remKey/stride)%stride,c=remKey%stride;
      const l=k+pop[C]-pop[R];
      if(R&1){put(mid,key-8*base,value);continue;}
      if(k<rem) {
        // New pending row whose endpoint factor is already paid, or is paid at closure.
        put(mid,key+stride*stride,-small[i]*value);
        put(mid,key+stride*stride+stride,value);
      }
      if(l>c)put(mid,key,small[l-c]*value);
      if(c>0&&i>0)put(mid,key-1,small[c*i]*value);
      if(swapped) {
        if(!(C&2))put(mid,key+2*base,value);
        if(!(C&4))put(mid,key+4*base,-value);
      }
    }
    for(const [key,value] of mid) {
      if(value===0n)continue;
      const block=Math.floor(key/base),R=block>>3,C=block&7;
      const remKey=key-block*base,k=Math.floor(remKey/(stride*stride)),r=Math.floor(remKey/stride)%stride,c=remKey%stride;
      function emit(rr,cc,kk,rrCount,ccCount,val) {
        const Rnext=rr>>1,Cnext=cc>>1,lNext=kk+pop[Cnext]-pop[Rnext];
        if(kk+pop[Cnext]>rem-1||lNext<0||rrCount>kk||ccCount>lNext)return;
        put(end,(8*Rnext+Cnext)*base+(kk*stride+rrCount)*stride+ccCount,val);
      }
      if(C&1){emit(R,C^1,k,r,c,value);continue;}
      emit(R,C,k,r,c,-small[i]*value);
      emit(R,C,k,r,c+1,value);
      if(k>r)emit(R,C,k-1,r,c,small[k-r]*value);
      if(r>0&&i>0)emit(R,C,k-1,r-1,c,small[r*i]*value);
      if(swapped) {
        if(!(R&2))emit(R|2,C,k,r,c,value);
        if(!(R&4))emit(R|4,C,k,r,c,-value);
      }
    }
    dp=end;
    answers.push(String(dp.get(0)||0n));
  }
  return answers;
}
module.exports={sweep};
if(require.main===module){
  const N=Number(process.argv[2]),natural=sweep(N,false),changed=sweep(N,true);
  console.log(JSON.stringify(natural.map((v,n)=>({n,natural:v,swapped:changed[n],gain:String(BigInt(changed[n])-BigInt(v))})),null,2));
}
