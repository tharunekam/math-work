"use strict";
// Independent integer replay. All totals supplied below are even multiples of six.
function edge(k,a,b){const d=(b-a+6*k)%(6*k);return (d>=k&&d<2*k)||(d>4*k&&d<=5*k)}
function energy(w){const k=w.length/6;let z=0;for(let i=0;i<w.length;i++)for(let j=0;j<i;j++)if(edge(k,i,j))z+=w[i]*w[j];return z}
function trueHalf(w){
 const k=w.length/6,ps=Array.from({length:k},(_,r)=>w.filter((_,j)=>j%k===r).reduce((a,b)=>a+b)),h=ps.indexOf(Math.max(...ps));
 if(h){const x=trueHalf(w.slice(h).concat(w.slice(0,h)));return x.slice(-h).concat(x.slice(0,-h))}
 const N=ps.reduce((a,b)=>a+b),choices=[];
 for(const seam of [0,1%k])for(let i=0;i<3;i++)for(let j=0;j<3;j++)if(i!==j){
 const ph=w.map((_,t)=>Math.floor(((t-seam+6*k)%(6*k))/k)%3),x=w.map((a,t)=>ph[t]===i?a:0),want=w.map((_,t)=>t).filter(t=>ph[t]===j);
 const bill=t=>x.reduce((v,a,e)=>v+(edge(k,t,e)?a:0),0);
 want.sort((a,b)=>bill(a)-bill(b));let left=N/6;for(const t of want){x[t]=Math.min(left,w[t]);left-=x[t]}if(left!==0)throw Error('short');choices.push(x)}
 if([0,1,2,3,4,5].every(a=>w[a*k]>0)){const x=w.map(()=>0);for(const a of [0,2,4])x[a*k]=w[a*k];
 if(k>1){const rest=trueHalf(w.filter((_,t)=>t%k!==0));let o=0;for(let j=0;j<w.length;j++)if(j%k!==0)x[j]=rest[o++]}
 choices.push(x)}return choices.sort((x,y)=>energy(x)-energy(y))[0]}
function run(){
 let seed=8584389;function rand(n){seed=(Math.imul(1664525,seed)+1013904223)>>>0;return Math.floor(n*seed/4294967296)}
 const P=[[2,2,2,2,2,2]];for(let j=0;j<=4;j++)for(let d=0;d<6;d++){const x=[j,4,4,4-j,0,0];P.push(x.slice(d).concat(x.slice(0,d)))}
 let num=0,wn=0,wd=1;for(let k=1;k<=9;k++)for(let h=0;h<(k===1?31:60);h++){
 const C=Array.from({length:k},(_,r)=>[k===1?h:rand(31),rand(14)+1]);if(k>1&&h%3===0)C[0]=[0,31];if(k>1&&h%5===0)C[1]=[9,37];
 const w=Array.from({length:6*k},(_,v)=>P[C[v%k][0]][Math.floor(v/k)]*C[v%k][1]),N=w.reduce((a,b)=>a+b);
 for(let i=0;i<w.length;i++)if(w[i]>0&&w.reduce((t,a,j)=>t+(edge(k,i,j)?a:0),0)*3<N)throw Error('degree');
 const x=trueHalf(w);if(x.some((a,i)=>a<0||a>w[i]||!Number.isInteger(a))||x.reduce((a,b)=>a+b)*2!==N)throw Error('capacity');
 const E=energy(x),den=N*N,z=5n*BigInt(den)-72n*BigInt(E);if(z<0n||z*z<13n*BigInt(den)**2n)throw Error('failed radical bound');
 num++;if(E*wd>wn*den){wn=E;wd=den}}
 function gcd(a,b){return b?gcd(b,a%b):a}const g=gcd(wn,wd);return {weightings:num,largest_index:9,one_column_profiles:P.length,maximum_observed:(wn/g)+'/'+(wd/g),checked_cap:'(5-sqrt(13))/72'}}

console.log(JSON.stringify(run()));
