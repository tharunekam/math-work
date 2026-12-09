function verify(){
 const assert=(p,m)=>{if(!p)throw Error(m)};
 const diff=(E,r,q)=>{E=BigInt(E);r=BigInt(r);q=BigInt(q);const x=q-E+1n-r,M=6n*q+E;let l=x*x,h=(x+r)**2n;for(let j=1n;j<=6n;j++){l*=(M+j)**3n;h*=(M-r+j)**3n}return l-h};
 let comparisons=0,pairChecks=0,shiftChecks=0,unrestricted=0,priorSaving=0,priorRows=0;const rows=[];
 const test=(E,r,q)=>{comparisons++;return diff(E,r,q)};
 for(const E of [1,2,74]){
  for(let r=1;r<=1024;r++){
   const first=E+r,old=Math.max(first,Math.ceil((10*E+9*r)/3));
   let lo=first,hi=old;assert(test(E,r,hi)>=0n,"upper bracket");
   while(lo<hi){let mid=Math.floor((lo+hi)/2);if(test(E,r,mid)>=0n)hi=mid;else lo=mid+1;}
   const Q=lo;assert(test(E,r,Q)>=0n,"threshold");
   if(Q>first)assert(test(E,r,Q-1)<0n,"lower bracket");
   for(const d of [1,10,100,1000])assert(test(E,r,Q+d)>0n,"tail");
   if(r>7*E-5)unrestricted++;
   if(E===74&&r<=214){priorSaving+=old-Q;priorRows++}
   rows.push({E,r,Q,old});
  }
 }
 assert(priorRows===214&&priorSaving===36120,"predecessor agreement");
 for(let u=1n;u<=20n;u++)for(let v=u;v<=40n;v++){
  for(let d=0n;d<u;d++){let a=u*u*(v*v-d*d)-v*v*(u*u-d*d);assert(a===(v*v-u*u)*d*d&&a>=0n,"pair identity");pairChecks++}
  for(let a=1n;a<=20n;a++){let h=v*(u+a)-u*(v+a);assert(h===(v-u)*a&&h>=0n,"shift identity");shiftChecks++}
 }
 return {rows:rows.length,unrestricted,priorRows,priorSaving,comparisons,pairChecks,shiftChecks,rowsData:rows};
}
console.log(JSON.stringify(verify(),null,2));
