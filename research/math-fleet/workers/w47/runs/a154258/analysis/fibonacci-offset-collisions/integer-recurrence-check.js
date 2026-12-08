function integerCollisionCheck(T=32,A=16,B=16){
 const F=[0n,1n];for(let i=2;i<=2*(T+7)+2;i++)F.push(F[i-1]+F[i-2]);
 const values=(t,h,a,b,mode)=>{
   const i=2*t+h, sub=a<=A?F[i-a]:mode==="lower"?F[i-a]:0n,
     add=b<=B?F[t-b]**2n:mode==="lower"?0n:F[t-b]**2n;
   return F[i]-sub-F[t]**2n+add;
 };
 function certify(h,a,b,sign){
  const mode=sign===1n?"lower":"upper";
  for(let t=T;t<=T+1;t++){
   const [x,y,z,w]=[0,2,4,6].map(k=>sign*values(t+k,h,a,b,mode));
   if(w!==8n*z-8n*y+x)throw Error("third-order recurrence");
   if(!(0n<x&&x<=y&&y-x<=z-y))return false;
  }
  return true;
 }
 const groups=[],survivors=[];let positive=0,negative=0;
 for(let h=-5;h<=2;h++){let sig="";
  for(let a=1;a<=A+1;a++)for(let b=1;b<=B+1;b++){
   if(certify(h,a,b,1n)){positive++;sig+="+";}
   else if(certify(h,a,b,-1n)){negative++;sig+="-";}
   else{sig+="0";survivors.push([h,a,b]);}
  }
  groups.push({h,signs:sig});
 }
 return {T,A,B,positive,negative,survivors,groups,exit:0};
}
if(typeof module!=="undefined")module.exports={integerCollisionCheck};
if(typeof require!=="undefined"&&require.main===module)console.log(JSON.stringify(integerCollisionCheck(),null,2));
