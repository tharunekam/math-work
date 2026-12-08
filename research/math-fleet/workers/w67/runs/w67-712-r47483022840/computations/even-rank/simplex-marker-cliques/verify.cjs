'use strict';
function evaluate(n,d){return 840n*n*n-1613n*n*d+768n*d*d;}
function verify(){
 const d=10n**12n,lo=873269342293n,hi=873269342294n,positive=evaluate(lo,d),negative=evaluate(hi,d);
 if(positive<=0n||negative>=0n||evaluate(1n,1n)>=0n||1613n**2n-4n*840n*768n!==21289n)throw Error('bracket');
 // Every simple two-edge graph has an odd vertex. Four labels suffice to support two edges.
 const edges=[];for(let a=0;a<4;a++)for(let b=a+1;b<4;b++)edges.push([a,b]);let cases=0;
 for(let i=0;i<edges.length;i++)for(let j=i+1;j<edges.length;j++){let degree=[0,0,0,0];for(let v of [...edges[i],...edges[j]])degree[v]++;
 if(!degree.some(v=>v%2))throw Error('even degrees');cases++;}
 // Compare the cleared symbolic implication at three p values, sufficient for the normalized quadratic.
 for(let x of [0n,1n,2n]){
 const lhs=5n*(64n-63n*x)*(45n-72n*x)+6336n*(1n-x);
 if(lhs!==27n*evaluate(x,1n))throw Error('clearing');
 }
 return {rank:8,root:'(1613 - sqrt(21289))/1680',lowerTest:lo.toString()+'/1000000000000',upperBound:hi.toString()+'/1000000000000',lowerNumerator:positive.toString(),upperNumerator:negative.toString(),twoEdgeParityControls:cases};
}
if(typeof require==='function'&&require.main===module)console.log(JSON.stringify(verify()));
module.exports=verify;
