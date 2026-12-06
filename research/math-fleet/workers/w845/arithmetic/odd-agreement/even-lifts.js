"use strict";
// Enumerate every four-factor raw lift of the prescribed even product jet.
function evenLifts(words, degree, each, cap=Infinity, prescribed=null) {
  const nmax=Math.floor(degree/2), ev=[1,3,5,7];
  const target=Array(nmax+1).fill(0);
  target[0]=1;
  for (let t=0;t<4;++t) {
    const k=t+1, s=words[ev[t]], prior=target.slice();
    if(s.length<Math.floor(nmax/k))throw Error("insufficient reference signs");
    for(let n=1;n<=nmax;++n)
      for(let j=1;k*j<=n;++j)
        target[n]+=(s[j-1]==="+"?1:-1)*prior[n-k*j];
  }
  if(prescribed!==null) {
    if(!Array.isArray(prescribed)||prescribed.length!==target.length||
       prescribed.some(x=>!Number.isSafeInteger(x))||prescribed[0]!==1)
      throw Error("invalid prescribed even-factor product");
    for(let n=0;n<=nmax;++n)target[n]=prescribed[n];
  }
  const signs=Array.from({length:5},()=>new Int8Array(nmax+1));
  const coeff=Array.from({length:5},()=>new Int32Array(nmax+1));
  for(let k=0;k<=4;++k)signs[k][0]=coeff[k][0]=1;
  let visits=0, leaves=0, stopped=false;
  function visit(n) {
    if(++visits>cap){stopped=true;return;}
    const old=Array(5).fill(0), active=[];
    let t=0;
    for(let k=1;k<=4;++k) {
      for(let j=1;k*j<n;++j)old[k]+=signs[k][j]*coeff[k-1][n-k*j];
      t+=old[k];
      if(n%k===0)active.push(k);
    }
    for(let mask=0;mask<(1<<active.length);++mask) {
      let v=t;
      for(const [i,k] of active.entries()){
        const s=(mask>>i)&1?-1:1;
        signs[k][n/k]=s;
        v+=s;
      }
      if(v!==target[n])continue;
      for(let k=1;k<=4;++k)
        coeff[k][n]=coeff[k-1][n]+old[k]+(n%k===0?signs[k][n/k]:0);
      if(n===nmax){
        ++leaves;
        const w=words.map((s,i)=>s.slice(0,Math.floor(degree/(i+1))));
        for (let t=0;t<4;++t)
          w[ev[t]]=Array.from(signs[t+1].slice(1,1+Math.floor(nmax/(t+1))),s=>s===1?"+":"-").join("");
        each(w);
      } else visit(n+1);
      if(stopped)return;
    }
  }
  visit(1);return {visits,leaves,complete:!stopped};
}
module.exports={evenLifts};
