const limit=10n**200n;
const fib=[0n,1n];
while(fib.at(-1)<=limit+4n)fib.push(fib.at(-1)+fib.at(-2));
const ordinary=fib.slice(2).filter(value=>value<=limit+4n);
const squared=fib.slice(2).filter(value=>value*value<=limit+4n);
const all=new Set(),eligible=new Set();
for(const a of ordinary)for(const b of squared){
 const sum=a+b*b;
 if(sum>limit+4n)break;
 all.add(sum);
 if((a&1n)||(b&1n))eligible.add(sum);
}
function starts(shifts){
 const out=[];
 for(const x of shifts){
   if(x>limit)continue;
   if([1n,2n,3n,4n].every(d=>shifts.has(x+d)))out.push(x.toString());
 }
 return out.sort((a,b)=>BigInt(a)<BigInt(b)?-1:1);
}
const result={limit:limit.toString(),ordinary_values:ordinary.length,squared_indices:squared.length,
all_shifts:all.size,eligible_shifts:eligible.size,all_five_starts:starts(all),eligible_five_starts:starts(eligible)};
if(result.all_five_starts.join(',')!=='2,3'||result.eligible_five_starts.join(',')!=='2,3')throw Error('five-run');
console.log(JSON.stringify(result,null,2));
