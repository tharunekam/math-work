"use strict";
const {cyclo,mul}=require("./cyclotomic-targets");
function gcd(a,b){while(b){[a,b]=[b,a%b];}return a;}
function phi(n){let x=n;for(let p=2;p*p<=n;p++)if(n%p===0){while(n%p===0)n/=p;x-=x/p;}if(n>1)x-=x/n;return x;}
function rootChoices(m,v){
 if(v===0)return [[]];
 const res=[];
 for(const first of [[],[1],[2],[1,2]]){
  let n=v-first.length;if(n<0||n%2)continue;const terms=first.map(a=>a*m);
  for(let pow=2;n;pow*=2){if(n% (2*pow)) {terms.push(2*pow*m);n-=pow;}}
  res.push(terms);
 }
 return res;
}
function search(s,{stopFirst=false,limit=Infinity}={}){
 if(!Number.isInteger(s)||s<0||s>35)throw Error("unsupported numerator degree");
 const ordinary={1:21,3:4,5:1,7:1,9:1},orders=[];
 for(let m=1;m<=Math.max(9,2*s*s);m+=2)if((ordinary[m]??0)>0||phi(m)<=s)orders.push([m,phi(m)]);
 const parity=[1,...Array(s).fill(0)];
 for(let k=1;k<=9;k++)for(let n=k;n<=s;n++)parity[n]^=parity[n-k];
 const live=[];let denoms=0,tuples=0,stopped=false,best=-1,bestInput=null;
 function probe(factors){
  const D=factors.reduce((a,k)=>mul(a,cyclo(k)),[1]),d=D.length-1;
  if(d<45||d>45+s||s>=d)throw Error("bad degree");
  const T=factors.reduce((a,k)=>a/gcd(a,k)*k,1);
  if(!Number.isSafeInteger(D.reduce((a,v)=>a+Math.abs(v),0)))throw Error("increase precision");
  denoms++;
  function assign(n,C){
   if(n<=s){for(const c of n===0?[1]:parity[n]?[1,-1]:[0]){C[n]=c;assign(n+1,C);if(stopped)return;}return;}
   tuples++;
   let i=s+1;
   for(;i<T;i++){
    let v=0;for(let j=1;j<=d&&j<=i;j++)v-=D[j]*C[i-j];
    if(Math.abs(v)>1)break;
    C[i]=v;
   }
   if(i-1>best){best=i-1;bestInput={factors:factors.slice(),prefix:C.slice(0,s+1),period:T};}
   if(i===T){
    let P=C.slice(0,s+1).map((_,u)=>D.slice(0,u+1).reduce((a,v,j)=>a+v*C[u-j],0));
    live.push({factors:factors.slice(),D,P,period:T,first:C.slice(0,40)});
    if(stopFirst)stopped=true;
   }
   if(tuples>=limit)stopped=true;
  }
  assign(0,[]);
 }
 function enumerate(i,left,factors){
  if(i===orders.length){probe(factors);return;}
  const [m,deg]=orders[i];
  for(let t=0;t*deg<=left;t++)for(const list of rootChoices(m,(ordinary[m]??0)+t)){
   enumerate(i+1,left-t*deg,factors.concat(list));if(stopped)return;
  }
 }
 enumerate(0,s,[]);
 return {s,denoms,tuples,stopped,best,bestInput,live};
}
module.exports={search};
