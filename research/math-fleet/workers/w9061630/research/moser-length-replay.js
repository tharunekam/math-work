function replay(){
  const limit=1_000_000,composite=new Uint8Array(limit+1),pr=[];
  for(let n=2;n<=limit;n++){if(composite[n])continue;if(n>2)pr.push(n);for(let k=n*n;k<=limit;k+=n)composite[k]=1}
  const pref=[0];for(const p of pr)pref.push(pref[pref.length-1]+p);
  const countBelow=(n)=>{let lo=0,hi=pr.length;while(lo<hi){const m=Math.floor((lo+hi)/2);if(pr[m]<=n)lo=m+1;else hi=m}return lo};
  const inputs=Array.from({length:8001},(_,i)=>i).concat([8192,10000,32768,50000,65536,100000,250000,524288,1000000]);
  let cases=0,classes=0,tightUpper=0,tightLower=0;const sample=[];
  for(const x of inputs){
    let J=0;while(pref[J+1]<x)J++;
    let exact=0,upper=0,loss=0;
    for(let j=1;j<=J;j++){
      let lo=0,hi=pr.length-j+1;
      while(lo<hi){const mid=Math.floor((lo+hi)/2);if(pref[mid+j]-pref[mid]<x)lo=mid+1;else hi=mid}
      const m=countBelow(Math.floor(Math.max(0,x-1)/j));const b=lo;
      if(b>m||m>b+j-1)throw Error(JSON.stringify({x,j,m,b}));
      tightUpper+=b===m;tightLower+=m===b+j-1;classes++;exact+=b;upper+=m;loss+=m-b;
    }
    if(2*loss>J*(J-1))throw Error("triangular loss");
    if(x<=512){let brute=0;for(let a=0;pr[a]<x;a++){let t=0;for(let b=a;b<pr.length;b++){t+=pr[b];if(t>=x)break;brute++}}if(brute!==exact)throw Error("independent direct odd-prime count")}
    if(x>=10000)sample.push({x,J,blocks:exact,primeSum:upper,gap:loss,triangularCap:J*(J-1)/2});
    cases++;
  }
  return {cases,classes,tightUpper,tightLower,bruteCutoffs:513,sample};
}
console.log(JSON.stringify(replay(),null,2));
