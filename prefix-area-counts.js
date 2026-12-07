'use strict';
function counts(m,limit){
 if(!Number.isSafeInteger(m)||m<1||!Number.isSafeInteger(limit)||limit<0)throw Error('count parameters');
 const half=Math.floor(limit/2),bit=Array.from({length:m},(_,j)=>1n<<BigInt(j));
 const initial=Array(half+1).fill(0n);initial[0]=1n;
 let layer=new Map([[0n,{sum:0,ways:initial}]]);
 for(let i=1;i<=m;i++){
  const next=new Map();
  for(const [mask,{sum,ways}] of layer)for(let j=1;j<=m;j++){
   if(mask&bit[j-1])continue;
   const prefix=sum+j-i*(i+1)/2;if(prefix<0)throw Error('sum of distinct labels');
   if(prefix>half)break;
   const newer=mask|bit[j-1];let entry=next.get(newer);
   for(let a=0;a+prefix<=half;a++)if(ways[a]){
    if(!entry){entry={sum:sum+j,ways:Array(half+1).fill(0n)};next.set(newer,entry);}
    entry.ways[a+prefix]+=ways[a];
   }
  }
  layer=next;
 }
 const row=layer.get((1n<<BigInt(m))-1n).ways;
 return Array.from({length:limit+1},(_,E)=>E%2?'0':String(row[E/2]));
}
module.exports={counts};