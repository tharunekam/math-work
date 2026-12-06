'use strict';
const check=(ok,why)=>{if(!ok)throw Error(why);};
function checkPrefixes(){
 function md(x,n){return (x%n+n)%n;}
 function inverse(x,n){let v=1n;for(let j=1n;j<n;j*=2n)v=md(v*(2n-x*v),n);return v;}
 function M(d,weights,n){const e=[1n];for(const w of weights){e.push(0n);for(let j=e.length-1;j;j--)e[j]=md(e[j]+w*e[j-1],n);}
 let f=1n,y=0n;for(let i=0;i<e.length;i++){y=md(y+f*e[i],n);f=md(f*(d+BigInt(i)),n);}return y;}
 let pairs=0,extensions=0,separated=0,ties=0,raised=0;
 for(let H=3;H<=7;H++){
  const bits=1n<<BigInt(H), low=Array.from({length:2**(H-1)},(_,i)=>Array.from({length:H-1},(_,j)=>j+1).filter(j=>i&(1<<(j-1))).map(e=>1n<<BigInt(e)));
  const tables=[1n,3n].map(d=>new Map(low.map(w=>[String(M(d,w,bits)),w])));
  check(tables.every(m=>m.size===low.length),'mask permutation');
  for(const A of [4,5,6])for(const s of [0,1,4,5,7])for(const ratio of [5,7,11,13])for(const smallOrd of [false,true]){
   const K=1n<<BigInt(A);let Q=BigInt(ratio)<<BigInt(s);while(Q<=K)Q+=2n<<BigInt(s);
   const b=H+Math.min(A,s),n=1n<<BigInt(b),residues=new Set();
   for(const E of low){const d=smallOrd?3n:1n,other=smallOrd?0:1,D=tables[other].get(String(M(d,E,bits)));
    const R=md(M(K,D,n)*inverse(M(Q,E,n),n),n);
    for(const high of [H,H+3]){
     const D1=[...D,1n<<BigInt(high)],E1=[...E,1n<<BigInt(high+1)];
     check(md(M(K,D1,n)*inverse(M(Q,E1,n),n),n)===R,'tail');extensions++;
    }
    pairs++;residues.add(String(R));
    if(s===A){
     const extra=(Q/K)%4n===3n?3:2,mod=1n<<BigInt(A+extra);
     check((M(K,D,mod)-M(Q,E,mod))%mod===0n,'tie cancellation');raised++;
    }
   }
   if(s!==A){check(residues.size===low.length,'separated distribution');separated++;}
   else ties++;
  }
 }
 return {prefixPairs:pairs,highExtensions:extensions,separatedTables:separated,tiedTables:ties,raisedTieChecks:raised};
}
module.exports={checkPrefixes};
if(require.main===module)console.log(JSON.stringify(checkPrefixes(),null,2));
