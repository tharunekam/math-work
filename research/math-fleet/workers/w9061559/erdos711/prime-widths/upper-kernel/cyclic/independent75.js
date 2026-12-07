"use strict";
const ps=[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59];
function countbits(x){let n=0;while(x){x&=x-1;n++;}return n;}
function checkByFilling(m,k){
  if(m<17||m>420)throw Error("Modulus outside verified key range");
  const orbit=ps.map(p=>Array.from(new Set(Array.from({length:Math.floor(111/p)},(_,j)=>j*p%m))));
  const cap=k-1,rad=m+1;
  let candidates=0,seeds=0,largestFill=0,found=null;
  for(let i=0;i<=ps.length-k&&!found;i++){
    const base=orbit[i],R=cap-base.length;
    if(R<0)continue;
    const ins=new Set(base);const remain=Array.from({length:m},(_,v)=>v).filter(v=>!ins.has(v));
    let cover=0,M=new Map();
    if(R>4)throw Error("Fill budget exceeds four");
    seeds++;largestFill=Math.max(largestFill,R);
    for(let h=i;h<ps.length;h++){
      if(orbit[h].length>cap)continue;
      for(let start=0;start<m;start++){
        const diff=orbit[h].map(y=>(y+start)%m).filter(y=>!ins.has(y)).sort((a,b)=>a-b);
        if(diff.length>R)continue;
        if(!diff.length){cover|=1<<h;break;}
        let key=0;for(const v of diff)key=key*rad+(v+1);
        M.set(key,(M.get(key)||0)|(1<<h));
      }
    }
    let keys=[0],picks=[];
    function rec(begin,unfilled,mask){
      if(!unfilled){candidates++;if(countbits(mask)>=k)found=[...base,...picks];return;}
      const n=keys.length;
      for(let h=begin;h<=remain.length-unfilled&&!found;h++){
        let x=remain[h],next=mask;
        for(let j=0;j<n;j++){const code=keys[j]*rad+x+1;keys.push(code);next|=M.get(code)||0;}
        picks.push(x);rec(h+1,unfilled-1,next);picks.pop();keys.length=n;
      }
    }
    rec(0,R,cover);
  }
  return {k,seeds,largestFill,candidates,found};
}
function verifySmaller(records){
  for(let m=1;m<75;m++){
    const record=records.find(r=>r.m===m);if(!record||!record.failure)throw Error("Absent smaller-modulus witness "+m);
    const {U,rows,k}=record.failure;
    if(new Set(U).size!==U.length || U.some(x=>!Number.isInteger(x)||x<0||x>=m)||rows.length!==k||U.length>=k||new Set(rows.map(v=>v[0])).size!==k)throw Error("Invalid witness size "+m);
    const inside=new Set(U);
    for(const [p,s] of rows){
      if(!ps.includes(p)||s<0||s>=m)throw Error("Invalid row "+m);
      for(let j=0;j<Math.floor(111/p);j++)if(!inside.has((s+j*p)%m))throw Error("Invalid witness incidence "+m);
    }
  }
  return 74;
}
function independentReport(least){
  const small=verifySmaller(least.records), cases=[];
  for(let k=2;k<=17;k++){
    const v=checkByFilling(75,k);if(v.found)throw Error("Counterexample at 75");cases.push(v);
  }
  return {scale:111,modulus:75,smallerFailureCertificatesChecked:small,
    candidates:cases.reduce((s,c)=>s+c.candidates,0),cases};
}
if(typeof module!=="undefined" && typeof process!=="undefined" && require.main===module){
 const fs=require("fs");const input=JSON.parse(fs.readFileSync(process.argv[2],"utf8"));
 process.stdout.write(JSON.stringify(independentReport(input))+"\n");
}
