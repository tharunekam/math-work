function verifySaturation(){
 const assert=(b,m)=>{if(!b)throw Error(m)};
 const t=91,p=7651,w=100,m=27,s=(m-1)/2,q=w-t+1;
 const off=w-q,extra=off-(t-1);
 assert(q===10&&q<=s&&extra===0,"saturation");
 let pairsChecked=0;
 for(let h=0;h<=2000;h++){
   assert(Math.floor((1+2*h)/2)===h,"odd budget");
   pairsChecked++;
 }
 const offLine=w-3,excess=offLine-t;
 const maxContribution=q-3-1;
 assert(excess===6&&maxContribution===excess&&excess>0,"uniqueness");
 const D=t*(w-1)-p;
 const row=[];
 for(let a=1;a<=13;a+=2){
   const N=Math.ceil(((w-1)*(w-2)+2*(t-1)*a-7*D)/16);
   assert(N>1,"must have multiple saturated planes");
   row.push({a,minSaturated:N});
 }
 return {v:2187,m,s,t,p,w,q,off,extra,offLine,excess,maxContribution,pairsChecked,row,contradiction:true};
}
console.log(JSON.stringify(verifySaturation(),null,2));
