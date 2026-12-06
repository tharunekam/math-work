'use strict';
const {ordinary}=require('./floor-lift.js');
function gcd(a,b){while(b)[a,b]=[b,a%b];return a;}
function divisors(n){const d=[];for(let k=1;k<=n;k++)if(n%k===0)d.push(k);return d;}
function phi(n){let c=0;for(let k=1;k<=n;k++)if(gcd(k,n)===1)c++;return c;}
function rankLower(size){let r=0;while(r*(r+1)<2*size)r++;return r;}
function compute(){
 const {period:T,parity}=ordinary(),ds=divisors(T), energy=new Map(),classes=[];
 for(const d of ds){
   const sums=Array(d).fill(0);for(let n=0;n<T;n++)sums[n%d]+=parity[n];
   let v=d*sums.reduce((a,z)=>a+z*z,0);
   for(const e of divisors(d))if(e<d)v-=energy.get(e);
   if(!Number.isSafeInteger(v)||v<0)throw Error('integer energy');
   energy.set(d,v);if(v>0)classes.push(d);
 }
 const totals=ds.map(g=>{const orders=[...new Set(classes.map(d=>d/gcd(d,g)))].sort((x,y)=>x-y);
   const size=orders.reduce((s,d)=>s+phi(d),0);
   return {g,period:T/g,orders,projectedFrequencies:size,rankLower:rankLower(size),
     jointStateLower:Math.ceil(rankLower(size)/45)};});
 return {T,parityOnes:parity.reduce((x,y)=>x+y,0),classes,missing:ds.filter(d=>!classes.includes(d)),
   frequencies:classes.reduce((n,d)=>n+phi(d),0),totals,
   asymptotic:totals.filter(x=>[1,32].some(a=>[1,9].some(b=>[1,5].some(c=>[1,7].some(d=>a*b*c*d===x.g)))))};
}
module.exports={compute};
if(require.main===module)console.log(JSON.stringify(compute(),null,2));
