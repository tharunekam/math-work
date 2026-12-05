'use strict';

function checkDistance(B,w){
 const price=new Int32Array(67*67),taken=new Uint8Array(67*67);
 for(const r of B)for(let j=1;j<6;j++)for(let k=0;k<j;k++)taken[67*r[j]+r[k]]=1;
 let sum=0;for(const [a,b,n]of w.weights){if(!Number.isInteger(n)||n<=0||a>=b||a<1||b>66||price[67*b+a])throw Error('invalid price');price[67*b+a]=n;sum+=n;}
 if(sum!==w.numeratorSum)throw Error('price sum');const chosen=[],counts=Array(w.baseline).fill(0);let nodes=0;
 function go(lo,cost,total){
   nodes++;if(chosen.length===6){counts[cost]++;if(total<(w.baseline-cost)*w.denominator)throw Error('infeasible rational dual');return;}
   for(let d=lo;d+5-chosen.length<=66;d++){let c=cost,p=total;for(const x of chosen){c+=taken[67*d+x];if(c>=w.baseline)break;p+=price[67*d+x];}
     if(c>=w.baseline)continue;chosen.push(d);go(d+1,c,p);chosen.pop();}
 }
 go(1,0,0);const minDeleted=Math.ceil((w.baseline*(143-B.length)*w.denominator-sum)/((15-w.baseline)*w.denominator));
 const leave=Array(7).fill(0);function cliques(P,n){leave[n]++;for(let j=0;j<P.length;j++)cliques(P.slice(j+1).filter(x=>!taken[67*x+P[j]]),n+1);}cliques(Array.from({length:66},(_,i)=>i+1),0);
 return {packing:B.length,leaveCliquesBySize:leave,candidateCountsByPreviouslyCoveredPairs:counts,searchNodes:nodes,priceDenominator:w.denominator,totalPriceNumerator:sum,baseline:w.baseline,minimumDeleted:minDeleted};
}

const fs=require('node:fs');
const path=require('node:path');
const read=name=>JSON.parse(fs.readFileSync(path.join(__dirname,name),'utf8'));
console.log(JSON.stringify(checkDistance(read('root-blocks.json'),read('pair-prices.json')),null,2));
