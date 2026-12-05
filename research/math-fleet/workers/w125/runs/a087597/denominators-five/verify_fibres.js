// Run with Node.js. BigInt is used for decimal words of arbitrary tested width.
function verifyFibres(){
 const mod=(n,d)=>(n%d+d)%d;
 const digits=Array.from({length:10},(_,i)=>i);
 for(const p of [1,2,3,4])for(const a of digits){
   const residues=digits.map(b=>mod(25*a+5*(5-2*p)*b,50));
   if(new Set(residues).size!==10)throw Error("noninjective predecessor code");
 }
 function diff(s){let z=0n;for(let i=1;i<s.length;i++)z=10n*z+BigInt(Math.abs(Number(s[i])-Number(s[i-1])));return z}
 function carry(s){return 25n*diff(s)-BigInt(s)}
 let orbit=[];
 for(const last of [0,5]){
   let k=0,a=last, states=[],startIndices=[];
   while(!states.some(p=>p[0]===a&&p[1]===k)){
     if(a&&k===-a)startIndices.push(states.length);
     states.push([a,k]);
     const pred=[];
     for(const b of digits){
       const n=k+a-25*Math.abs(a-b);
       if(n%10===0&&(n/10+b)%5===0)pred.push([b,n/10]);
     }
     if(pred.length!==1)throw Error("incorrect inverse");
     [a,k]=pred[0];
   }
   if(states[0][0]!==a||states[0][1]!==k)throw Error("unexpected preperiod");
   orbit.push({last,states,startIndices});
 }
 const emitted=[];
 for(let m=1;m<100000;m++)if(carry(String(m))===0n)emitted.push(m);
 if(String(emitted)!=="325,5325")throw Error("finite check failed");
 const collisions=[];
 for(let w=2;w<=40;w++){
   const pref=w===2?'':'1'.repeat(w-3)+'2',x=pref+'10',y=pref+'35';
   if(carry(x)!==carry(y)||x.length!==w||x===y)throw Error("sharpness failed");
   if(w<=5)collisions.push([x,y,String(carry(x))]);
 }
 for(let k=0;k<=80;k++){
   if(carry('325'+'5325'.repeat(k))!==0n||carry('5325'.repeat(k+1))!==0n)throw Error("classified word failed");
 }
 return {orbit,collisions,smallPositiveZeros:emitted,sharpWidthsTested:[2,40],familyRepetitionsTested:[0,80]};
}
console.log(JSON.stringify(verifyFibres(),null,2));
