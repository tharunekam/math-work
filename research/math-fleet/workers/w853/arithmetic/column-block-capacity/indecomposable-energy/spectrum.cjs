'use strict';
function primitiveSpectrum(m,halfCap){
 if(m<2||m>30)throw Error('supported lengths are 2 through 30');
 const full=2**m-1;let states=new Map([[0,new Map([[0,1n]])]]);
 for(let pos=0;pos<m;pos++){
   const next=new Map,sorted=2**(pos+1)-1;
   for(const[mask,poly]of states){
     let extra=0,missing=0;
     for(let d=0;d<m;d++){
       const bit=2**d;
       if((mask&bit)===0){
         const key=mask+bit;
         if((key!==sorted||pos+1===m)&&extra<=halfCap){
           let target=next.get(key);
           for(const[e,ways]of poly){
             const v=extra+e;if(v>halfCap)continue;
             if(!target){target=new Map;next.set(key,target)}
             target.set(v,(target.get(v)||0n)+ways);
           }
         }
         missing++;
       }
       extra+=missing;
     }
   }
   states=next;
 }
 const p=states.get(full)||new Map;
 return Array.from({length:halfCap+1},(_,i)=>String(p.get(i)||0n));
}

function allOrderSpectrum(primitive,N,j){
 const A=Array.from({length:N+1},()=>Array(j+1).fill(0n));A[0][0]=1n;
 for(let m=1;m<=N;m++){
   A[m]=A[m-1].slice();
   for(let t=2;t<=m&&2*t-3<=j;t++){
     const B=primitive[t];if(!B)throw Error('missing primitive length '+t);
     for(let q=2*t-3;q<=j;q++){
       const count=BigInt(B[q]);if(count===0n)continue;
       for(let r=0;r+q<=j;r++)A[m][r+q]+=count*A[m-t][r];
     }
   }
 }
 return A.map(x=>x.map(String));
}

function directPrimitive(m){
 const a=Array.from({length:m},(_,i)=>i),bins=Array(100).fill(0n);
 function walk(k){
   if(k===m){
     let mx=-1,e=0;
     for(let i=0;i<m;i++){mx=Math.max(mx,a[i]);if(i<m-1&&mx===i)return;e+=(a[i]-i)**2}
     if(e/2<bins.length)bins[e/2]++;return;
   }
   for(let j=k;j<m;j++){[a[k],a[j]]=[a[j],a[k]];walk(k+1);[a[k],a[j]]=[a[j],a[k]]}
 }
 walk(0);return bins.map(String);
}

function certify(){
 const assert=require('node:assert/strict'),{inversionHistogram}=require('../order32/full-and-inner-frontier/inverse-histogram.js');
 const halfCap=58,primitive={};
 for(let m=2;m<=Math.floor((2*halfCap+6)/4);m++){
   const row=primitiveSpectrum(m,halfCap);
   assert.equal(row.findIndex(v=>v!=='0'),2*m-3);
   assert.equal(row[2*m-3],m===2?'1':'2');
   if(m<=9)assert.deepEqual(row,directPrimitive(m).slice(0,halfCap+1));
   primitive[m]=row;
 }
 const full=allOrderSpectrum(primitive,99,halfCap);
 for(const n of [10,18,25,29,32])assert.deepEqual(full[n-1],inversionHistogram(n,2*halfCap));
 const orders={};for(const n of [30,31,32,33,40,47,48,49,50,100])orders[n]=full[n-1];
 return {maximumEnergy:116,coordinate:'half of squared displacement',primitiveByLength:primitive,wholeSpectrumByToeplitzOrder:orders};
}
module.exports={primitiveSpectrum,allOrderSpectrum,certify};
if(require.main===module){
 const r=certify();require('node:assert/strict').deepEqual(r,require('./spectrum.json'));
 if(process.argv.length>2){const n=Number(process.argv[2]);if(!Number.isSafeInteger(n)||n<2)throw Error('expected Toeplitz order >= 2');console.log(JSON.stringify(allOrderSpectrum(r.primitiveByLength,n-1,58)[n-1]));}
 else console.log(JSON.stringify({maximumEnergy:r.maximumEnergy,primitiveLengths:Object.keys(r.primitiveByLength).length,orders:Object.keys(r.wholeSpectrumByToeplitzOrder).map(Number)}));
}
