"use strict";
function siblingReceipt() {
 const A=(13313n**64n+1n)/2n,B=(39937n**64n+1n)/2n,C=(2n**3328n+1n)/((2n**256n+1n)*13313n*39937n),values=[];
 const verify=(cond)=>{if(!cond)throw Error("invalid sibling identity");};
 for(const [name,N,cap] of [["A",A,424],["B",B,474],["C",C,1507]]){
  let best=0,column=null,globalGap=0,atGap=0;
  for(let m=1;m<=N.toString(2).length+3;m++){
   const residue=N%(1n<<BigInt(m)),gap=m-residue.toString(2).length+1;
   if(gap>globalGap){globalGap=gap;atGap=m;}
  }
  for(let sum=cap+1;sum<=2*cap;sum++){
   const m=sum-cap,D=1n<<BigInt(m),residue=N%D,productFloor=1n<<BigInt(sum-2);
   if(residue*productFloor>=2n*N){best=sum-1;column={sum,m,residue:String(residue),productFloorBits:sum-1,margin:String(residue*productFloor-2n*N)};break;}
  }
  verify(column);values.push({name,sourceBits:N.toString(2).length,oneChildCap:cap,positiveGap:globalGap,positiveGapAt:atGap,bestSum:best,column});
 }
 const valuation=(n)=>{let j=0;while(n%2===0){j++;n/=2;}return j;};
 let roots=0,pairs=0,columns=0;
 for(let N=3;N<=4001;N+=2)for(let s=3;s<=N;s+=2)if(N%s===0){
  roots++;const k=N/s;
  for(let t=3;t*t<=s+1;t+=2)if((s+1)%t===0)for(let u=t;t*u<=s+1;u+=2)if((s+1)%(t*u)===0){
   const h=k*((s+1)/(t*u)),v=valuation(t+1),w=valuation(u+1),m=Math.min(v,w);
   verify(h>k&&N-(h-k)===h*(t*u-1)&&(h-k)%(2**m)===N%(2**m)&&(h-k)*t*u<2*N);
   for(let j=1;j<=m;j++){verify((N%(2**j))*(2**(v+w-2))<2*N);columns++;}
   pairs++;
  }
 }return {values,controls:{largestOddN:4001,roots,pairs,columns},symbolicSiblingTotal:2864-1507-424+values[2].bestSum};
}
module.exports={siblingReceipt};
if(require.main===module){const x=siblingReceipt();require("node:assert/strict").deepEqual(x,require("./sibling-receipt.json"));console.log(x.values.map(y=>[y.name,y.bestSum]),x.controls,x.symbolicSiblingTotal);}
