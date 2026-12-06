"use strict";
function check(ok,label){if(!ok)throw Error(label);}
function pop(x){let k=0;while(x){x&=x-1;k++;}return k;}
function abs(x){return x<0n?-x:x;}
const C=Array.from({length:49},(_,n)=>{
  const a=[1n];for(let i=1;i<=n;i++)a.push(a[i-1]*BigInt(n-i+1)/BigInt(i));return a;
});
const choose=(n,k)=>k<0||k>n?0n:C[n][k];
function multiplier(d,k,s) {
  let v=0n;
  for(let t=0;t<=Math.min(k,s);t++)v+=(t%2?-1n:1n)*choose(s,t)*choose(d-s,k-t);
  return v;
}
let recurrences=0,operatorBounds=0,paritySymmetries=0;
for(let d=2;d<=48;d++)for(let k=0;k<=d-2;k++)for(let s=0;s<=d;s++){
  const v=multiplier(d,k,s),w=multiplier(d,k+2,s),a=choose(d,k),b=choose(d,k+2);
  const diff=w*a-v*b,D=d-2,L=Math.min(k,D-k);
  if(s===0||s===d)check(diff===0n,"constant/parity endpoints");
  else{
    const K=Math.min(s-1,D-s+1),y=multiplier(D,k,s-1),z=choose(D,k);
    check(diff*BigInt(d*(d-1))*z===-4n*BigInt(s*(d-s))*y*a*b,"two-step multiplier recurrence");
    check(abs(y)*choose(D,L)===abs(multiplier(D,L,K))*z,"sample/sign complement symmetry");
    paritySymmetries++;
  }
  recurrences++;
  if(d>=8&&L>0){check(abs(diff)*BigInt(L)<=24n*a*b,"uniform shell operator bound");operatorBounds++;}
}

let parityRows=0,conditionalFrechet=0,walshBudgets=0;
for(let m=3;m<=5;m++){
  const bits=m-1,N=1<<bits;
  for(let f=0;f<2**N;f++){
    const ones=pop(f);let squares=0;
    for(let j=0;j<bits;j++){
      const D=(N-1)^(1<<j),fcount=[0,0],gcount=[0,0];
      for(let x=0;x<N;x++){
        const parity=pop(x&D)%2,b=(f>>x)&1;
        fcount[parity]+=b;gcount[parity]+=b*((f>>(x^(1<<j)))&1);
      }
      const c=fcount[0]-fcount[1];squares+=c*c;
      for(let p=0;p<2;p++){
        check(2*fcount[p]===ones+(p?-1:1)*c,"fresh-parity conditional Walsh readback");
        check(gcount[p]>=2*fcount[p]-N/2,"fresh-parity two-edge lower bound");conditionalFrechet++;
      }
    }
    check(squares<=N*ones-ones*ones,"distinct fresh-parity coefficient budget");walshBudgets++;parityRows++;
  }
}

// Enumerate both marked row tables on every Q4 face. The even-site
// encoding is the upper n-1 bits with the lowest input bit determined.
const n=4,N=8,d=2,rows=256;
let layerMixtures=0,faceProducts=0;
for(let i=0;i<1;i++){
  const j=1,step=((1<<i)^(1<<j))>>1,flags=Array.from({length:rows},(_,f)=>{
    let result=0;
    for(let x=0;x<N;x++)result|=(((f>>x)&(f>>(x^step))&1)<<x);
    return result;
  });
  for(let f=0;f<rows;f++)for(let g=0;g<rows;g++){
    const u=flags[f],v=flags[g];
    for(let mask=1;mask<4;mask++)for(let parity=0;parity<2;parity++){
      const shifts=[0,1,2,3].filter(z=>!(z&~mask)&&pop(z)%2===parity);
      let literal=0,projected=0,lower=0;
      for(let x=0;x<N;x++)for(const z of shifts)
        literal+=((u>>x)&1)*((v>>(x^(z<<1)))&1);
      for(let outside=0;outside<4;outside++)if(!(outside&mask)){
        const fs=[0,0],gs=[0,0],us=[0,0],vs=[0,0];
        for(let x=0;x<N;x++)if(((x>>1)&~mask)===outside){
          const p=pop((x>>1)&mask)%2;
          fs[p]+=(f>>x)&1;gs[p]+=(g>>x)&1;
          us[p]+=(u>>x)&1;vs[p]+=(v>>x)&1;
        }
        for(let p=0;p<=1;p++){
          projected+=us[p]*vs[p^parity];
          const size=2*shifts.length;
          lower+=Math.max(0,2*fs[p]-size)*Math.max(0,2*gs[p^parity]-size);
        }
      }
      // There are two even sites per setting of the fresh coordinates.
      check(projected===2*literal,"parity-filtered face product");
      check(projected>=lower,"product of two conditional surpluses");
      layerMixtures++;faceProducts++;
    }
  }
}
console.log(JSON.stringify({recurrences,operatorBounds,paritySymmetries,parityRows,conditionalFrechet,walshBudgets,layerMixtures,faceProducts},null,2));
