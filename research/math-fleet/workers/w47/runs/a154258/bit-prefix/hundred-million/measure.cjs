function sunSharpInterval(first,last,cap){
 const fib=[0,1];while(fib.at(-1)<=cap)fib.push(fib.at(-1)+fib.at(-2));
 const all=new Map();
 for(let s=2;s<fib.length;s++)for(let t=2;t<fib.length;t++){
   const u=fib[s]+fib[t]*fib[t];
   if(u<=cap&&((fib[s]&1)||(fib[t]&1))&&!all.has(u))all.set(u,{u,s,t,fs:fib[s],ft:fib[t]});
 }
 const sorted=[...all.values()].sort((a,b)=>a.u-b.u);
 const even=sorted.filter(z=>z.u%2===0).map(z=>z.u),odd=sorted.filter(z=>z.u%2===1).map(z=>z.u);
 const bits=new Uint8Array(Math.floor(last/2)+1);bits[0]=1;
 for(let p=3;p*p<=last;p+=2){if(bits[p>>>1])continue;for(let j=p*p>>>1;j<bits.length;j+=p)bits[j]=1;}
 const counts=new Map(),firstAt=new Map(),firstMissing=[];
 let missing=0;
 for(let n=first;n<=last;n++){
   const choices=n%2===1?even:odd;
   let u=null;
   for(let i=0;i<choices.length;i++){const price=n-choices[i];if(price<3)break;if(!bits[price>>>1]){u=choices[i];break;}}
   if(u===null){missing++;if(firstMissing.length<20)firstMissing.push(n);continue;}
   counts.set(u,1+(counts.get(u)||0));if(!firstAt.has(u))firstAt.set(u,n);
 }
 const histogram=[...counts.entries()].sort(([a],[b])=>a-b).map(([u,count])=>({u,count,first:firstAt.get(u),...all.get(u)}));
 const max=histogram.at(-1);return {first,last,cap,eligibleShifts:sorted.length,checked:last-first+1,missing,firstMissing,leastUniformBudget:missing?null:max.u,extreme:max,attainingPrime:max.first-max.u,histogram};
}


const rows=[];
for (let block=4;block<10;block++) rows.push(sunSharpInterval(10000000*block+1,10000000*(block+1),1000000));
console.log(JSON.stringify(rows,null,2));
