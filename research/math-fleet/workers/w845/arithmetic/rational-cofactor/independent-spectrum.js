"use strict";
// Independent modular test; a single nonzero evaluation at a primitive
// q-th root proves the cyclotomic component of order q is nonzero over Q.
function check(){
 const T=10080,S=[1,...Array(T-1).fill(0)];
 for(let k=1;k<=9;k++)for(let n=k;n<T;n++)S[n]=(S[n]+S[n-k])%2;
 function prime(p){for(let j=2;j*j<=p;j++)if(p%j===0)return false;return true;}
 function power(a,e,p){let r=1;while(e){if(e%2)r=r*a%p;a=a*a%p;e=Math.floor(e/2);}return r;}
 let p=T+1;while(!prime(p))p+=T;
 let w=2;while(!(power(w,T,p)===1&&[2,3,5,7].every(j=>power(w,T/j,p)!==1)))w++;
 let count=0,orders=[];
 for(let q=1;q<=T;q++)if(T%q===0){
  const z=power(w,T/q,p);let v=0;for(let n=S.length-1;n>=0;n--)v=(v*z+S[n])%p;
  let mult=0;for(let j=1;j<=q;j++){let a=j,b=q;while(b)[a,b]=[b,a%b];if(a===1)mult++;}
  if(v)count+=mult;
  orders.push({q,value:v,degree:mult});
 }
 return {field:p,primitive:w,count,orders};
}
module.exports={check};