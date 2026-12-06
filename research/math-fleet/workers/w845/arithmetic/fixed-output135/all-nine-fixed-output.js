"use strict";
const fs=require("node:fs");
const {signRows,product}=require("./frozen-raw-search");

// Factor a prescribed flat polynomial jet into all nine unrestricted dense
// sign rows. Masks use the increasing list of divisors k<=9 at that weight.
function factorOutput(seed,request,visit=null) {
  const {horizon,cap=Infinity,requiredOddDepartureBy=null,hold=0,stem=null}=request;
  if(!Number.isInteger(horizon)||horizon<1||horizon>150||!Number.isInteger(hold)||
     hold<0||hold>horizon||(hold>0&&!stem)||
     (requiredOddDepartureBy!==null&&(!Number.isInteger(requiredOddDepartureBy)||
       requiredOddDepartureBy<1||requiredOddDepartureBy>horizon)))
    throw Error("invalid prefix dimensions");
  const original=signRows(seed,horizon),target=product(original,horizon);
  if(target.some(x=>Math.abs(x)>1))throw Error("the specified output is not flat");
  const fixed=hold?signRows(stem,hold):null;
  const a=Array.from({length:10},()=>new Int8Array(horizon+1));
  const p=Array.from({length:10},()=>new Int32Array(horizon+1));
  for(let k=0;k<=9;++k)a[k][0]=p[k][0]=1;
  const active=Array.from({length:horizon+1},(_,n)=>
    Array.from({length:9},(_,i)=>i+1).filter(k=>n%k===0));
  const masks=active.map(ks=>{
    const lists=Array.from({length:ks.length+1},()=>[]);
    for(let mask=0;mask<2**ks.length;++mask){
      let bits=mask,count=0;
      while(bits){bits&=bits-1;++count;}
      lists[count].push(mask);
    }
    return lists;
  });
  const fixedMasks=Array(hold+1).fill(0);
  for(let d=1;d<=hold;++d)for(const [i,k]of active[d].entries())
    if(fixed[k-1][d/k]===-1)fixedMasks[d]|=1<<i;
  const old=Array.from({length:horizon+1},()=>new Int32Array(10));
  const layers=Array(horizon+1).fill(0);layers[0]=1;
  let visits=0,complete=true;
  function walk(n,first) {
    if(++visits>cap){complete=false;return;}
    const o=old[n],ks=active[n];
    let drift=0;
    for(let k=1;k<=9;++k){
      let s=0;
      for(let j=1;j*k<n;++j)s+=a[k][j]*p[k-1][n-k*j];
      o[k]=s;drift+=s;
    }
    const negatives=(drift+ks.length-target[n])/2;
    const options=masks[n][negatives];
    if(!options)return;
    for(const mask of options){
      if(n<=hold&&mask!==fixedMasks[n])continue;
      let changed=first;
      for(let i=0;i<ks.length;++i){
        const k=ks[i],s=(mask>>i)&1?-1:1;
        a[k][n/k]=s;
        if(!changed&&k%2&&original[k-1][n/k]!==s)changed=n;
      }
      if(requiredOddDepartureBy!==null&&n>=requiredOddDepartureBy&&
         (!changed||changed>requiredOddDepartureBy))continue;
      for(let k=1;k<=9;++k)
        p[k][n]=p[k-1][n]+o[k]+(n%k===0?a[k][n/k]:0);
      ++layers[n];
      if(n<horizon){walk(n+1,changed);if(!complete)return;}
      else if(visit){
        const w=a.slice(1).map((s,i)=>Array.from(s.slice(1,1+Math.floor(n/(i+1))),
                                          v=>v===1?"+":"-").join(""));
        visit(w,layers[n]-1,changed);
      }
    }
  }
  walk(1,0);
  return {request,visits,complete,layers};
}
module.exports={factorOutput};
if(require.main===module){
 const seed=JSON.parse(fs.readFileSync(process.argv[2],"utf8")).rows;
 const request=JSON.parse(fs.readFileSync(process.argv[3],"utf8"));
 console.log(JSON.stringify(factorOutput(seed,request)));
}
