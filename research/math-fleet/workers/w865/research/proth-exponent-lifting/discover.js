"use strict";
function power(b,e,m){let z=1;while(e){if(e%2)z=z*b%m;b=b*b%m;e=Math.floor(e/2);}return z;}
function gcd(a,b){while(b){let t=a%b;a=b;b=t;}return a;}
function primeTable(bound){
 const spf=new Uint32Array(bound+1),table=[];
 for(let p=2;p<=bound;p++)if(!spf[p]){
   for(let j=p;j<=bound;j+=p)if(!spf[j])spf[j]=p;
 }
 for(let q=5;q<=bound;q++)if(spf[q]===q){
   let ord=q-1,v=q-1;
   while(v>1){let l=spf[v];while(v%l===0)v/=l;while(ord%l===0&&power(2,ord/l,q)===1)ord/=l;}
   table.push({q,ord});
 }
 return table;
}
function discover(primeBound=10000,multLimit=500,rounds=80){
 const table=primeTable(primeBound),small=[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97];
 let M=1n,steps=[];
 for(let round=0;round<rounds;round++){
   const classes=[];
   for(const {q,ord} of table){
     const rem=Number(M%BigInt(ord)),d=ord/gcd(rem,ord);if(d===1||d>multLimit)continue;
     const base=power(2,rem,q),allowed=new Uint8Array(d);let x=1,all=true;
     for(let i=0;i<d;i++){allowed[i]=power((3*x+1)%q,(q-1)/2,q)===1?1:0;all=all&&!!allowed[i];x=x*base%q;}
     if(!all)classes.push({q,d,allowed});
   }
   let best=null;
   for(let F=2;F<=multLimit;F++){
     const list=classes.filter(c=>F%c.d===0);if(!list.length)continue;
     const good=new Uint8Array(F).fill(1),used=[];
     for(const c of list){let changed=false;for(let i=1;i<F;i++)if(good[i]&&!c.allowed[i%c.d]){good[i]=0;changed=true;}
       if(changed)used.push(c.q);
     }
     let gain=F;for(let i=1;i<F&&gain>1;i++)if(good[i])gain=gcd(gain,i);
     if(gain>1&&(!best||gain>best.gain||gain===best.gain&&used.length<best.primes.length))best={period:F,gain,primes:used,allowed:[...good.keys()].filter(i=>good[i])};
   }
   if(!best)break;steps.push({before:String(M),...best});M*=BigInt(best.gain);
 }
 return {primeBound,multLimit,modulus:String(M),steps,originalRootVerdict:null};
}
module.exports={power,gcd,primeTable,discover};
if(require.main===module)console.log(JSON.stringify(discover(),null,2));
