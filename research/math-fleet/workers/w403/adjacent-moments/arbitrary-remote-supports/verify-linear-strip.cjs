'use strict';
function v2(z){let v=0;while(z%2n===0n){z/=2n;v++;}return v;}
function fact(n){let p=1n;for(let i=2;i<=n;i++)p*=BigInt(i);return p;}
function falling(n,h){let p=1n;for(let i=0;i<h;i++)p*=BigInt(n-i);return p;}
function moment(d,A){
 const e=[1n];
 for(const x of A){e.push(0n);for(let i=e.length-1;i>0;i--)e[i]+=x*e[i-1];}
 let c=1n,y=e[0];for(let i=1;i<e.length;i++){c*=BigInt(d+i-1);y+=c*e[i];}return y;
}
function run(){
 let bounds=0,initial=0,opposite=0,forward=0,reverse=0;
 for(let A=0;A<128;A++){
  const w=[];for(let i=1;i<=7;i++)if(A&(1<<(i-1)))w.push(1n<<BigInt(i));
  for(let d=1;d<=20;d++){
   const q=BigInt(d),den=moment(d,w),num=q*moment(d+1,w),deficit=(q+BigInt(w.length))*den-num;
   if(deficit<0n || deficit*q>=den)throw Error('omission bound');bounds++;
  }
 }
 const fs=Array.from({length:102},(_,n)=>fact(n));
 for(let k=3;k<=72;k++)for(let j=5;j<=72;j++){
  if(k>j+2){
   const a=BigInt(v2(fs[k])),b=BigInt(v2(fs[j+2]));
   for(let N=j+4;N<=100;N++){
    const m=Math.max(2*N,k);
    if((falling(m,k)<<b)<(4n*falling(N,j)<<a))throw Error('forward factorial arithmetic');forward++;
   }
  }else if(j>=k){
   const a=BigInt(v2(fs[k])),b=BigInt(v2(fs[j+2]));
   for(let m=k+2;m<=100;m++){
    const N=Math.max(2*m,j+4);
    if((falling(N,j)<<a)<(falling(m,k)<<b))throw Error('reverse factorial arithmetic');reverse++;
   }
  }
 }
 for(let n=1;n<=999;n+=2){if(2*(n+2)-1>2001)throw Error('exceptional census ceiling');initial++;}
 for(let m=1;m<=1001;m+=2){if(2*m-3>2001)throw Error('ordinary census ceiling');opposite++;}
 return {weightedMomentBounds:bounds,forwardFallingComparisons:forward,reverseFallingComparisons:reverse,
  exceptionalOddOrdersThrough999:initial,ordinaryOddOrdersThrough1001:opposite};
}
console.log(JSON.stringify(run(),null,2));