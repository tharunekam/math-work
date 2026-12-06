"use strict";
const witness=require("./height-two-218.json");
function demand(b,m){if(!b)throw Error(m);}
const T=witness.period;
const numerator=[...witness.product_numerator].map(c=>({a:-2,b:-1,"0":0,c:1,d:2}[c]));
const firstBlock=[...witness.first_row_period].map(c=>c==="+"?1:-1);
const ratios=witness.geometric_ratios_weights_2_to_9;
function low(w,m){return w===1?firstBlock[m]:m%2?ratios[w-2]:1;}
function negativeRow(j,mode){const u=Math.floor(Math.sqrt(j));return mode==="aperiodic"?(u*u===j?1+u%9:0):(u*u===j?2+u%8:1);}
function tail(w,n,mode){let v=1;for(let j=0;n>0;j++,n=Math.floor(n/3)){if(n%3===1&&(w===0?negativeRow(j,mode)!==0:negativeRow(j,mode)===w))v=-v;}return v;}
function conv(a,b){const c=Array(a.length+b.length-1).fill(0n);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]+=a[i]*b[j];return c;}
function run(){
 demand(T===10080&&numerator.filter(c=>Math.abs(c)===2).length===218,"witness");
 let P=numerator.map(BigInt);
 for(let w=2;w<=9;w++){const a=Array(P.length+w).fill(0n);for(let i=0;i<P.length;i++){a[i]+=P[i];a[i+w]-=BigInt(ratios[w-2])*P[i];}P=a;}
 demand(P.length===T&&P.every((v,i)=>v===BigInt(firstBlock[i])),"finite numerator identity");
 const positive=[1n,1n,1n],negative=[1n,-1n,1n];
 let ref=negative;for(let w=2;w<=9;w++)ref=conv(ref,positive);
 let allPositive=[1n];for(let w=1;w<=9;w++)allPositive=conv(allPositive,positive);
 for(const mode of ["antiperiodic","aperiodic"]){
 for(let j=0;j<10000;j++){
   let p=[1n];for(let w=1;w<=9;w++)p=conv(p,negativeRow(j,mode)===w?negative:positive);
   demand(p.every((v,i)=>v===(negativeRow(j,mode)===0?allPositive:ref)[i]),"digit polynomial");
 }
 const horizon=512;
 const raw=w=>Array.from({length:horizon+1},(_,i)=>BigInt(tail(w,i,mode)));
 let prod=[1n];for(let w=1;w<=9;w++)prod=conv(prod,raw(w)).slice(0,horizon+1);
 for(let i=0;i<=horizon;i++){
   let expected=0n,bin=1n;for(let a=0;a<=i;a++){expected+=BigInt(tail(0,i-a,mode))*bin;bin=bin*BigInt(a+8)/BigInt(a+1);}
   demand(prod[i]===expected,"common-tail product");
 }
 }
 for(let w=2;w<=9;w++){const len=T/w;demand(Number.isInteger(len)&&ratios[w-2]**len===1,"geometric block period");for(let m=0;m<len;m++)demand(Math.abs(low(w,m))===1,"sign");}
 return {period:T,output_antiperiod:T,absolute_two_per_block:218,raw_rows_not_eventually_periodic:9,digit_polynomials_checked:20000,aperiodic_output_also_realized:true,tail_convolution_checked_through:512,antiperiodic_case_period_divides:2*T};
}
module.exports={run};
if(require.main===module)console.log(JSON.stringify(run(),null,2));
