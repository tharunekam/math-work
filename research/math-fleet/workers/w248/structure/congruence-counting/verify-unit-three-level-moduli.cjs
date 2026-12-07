'use strict';
const {centralBoard,assign,bareUnion,physical}=require('./verify-three-lower-left-levels.cjs');
function gcd(a,b){return b?gcd(b,a%b):a;}
function strip(bad){
 const edges=[];
 for(let b=-4;b<=4;b++)for(let i=0;i<Number(Math.abs(b)<=1)+Number(bad.includes(b));i++)
   edges.push([b,b-1,b+1].filter(x=>Math.abs(x)<=4));
 if(assign(edges)!==edges.length)throw Error('bad ordinary column '+bad);
 return edges.length;
}
function check(limit=65){
 let finite=[],columns=0,four=0;const seen=new Set(),actual=[];
 for(let m=11;m<=34;m++)for(let t=2;t<m-1;t++)if(gcd(t,m)===1){
   finite.push([m,t,centralBoard(t,m)]);
   for(let a=5;a<m-4;a++){
     const bad=[];
     for(let b=-4;b<=4;b++)if([0,1,m-1].includes(((a*b-t)%m+m)%m))bad.push(b);
     seen.add(bad.join(','));columns++;strip(bad);if(bad.length>3)four++;
   }
 }
 const alternating=strip([-3,-1,1,3]),small=[];
 for(let m=3;m<=10;m++)for(let l=1;2*l<m;l++)if(gcd(m,l)===1){
   const q=bareUnion(m,l,true);small.push(q);
   if((q.targets===2*q.sources)!==(m===9&&l===2))throw Error('small classification');
 }
 for(let m=11;m<=limit;m++){
   let cases=0,targets=0;
   for(let l=1;2*l<m;l++)if(gcd(m,l)===1&&![1,m-1].includes(l*l%m)){targets+=physical(m,l);cases++;}
   actual.push([m,cases,targets]);
 }
 return {finite,columns,distinctColumns:seen.size,four,alternating,small,actual};
}
if(require.main===module)console.log(JSON.stringify(check()));
module.exports={check};
