const V=Array.from({length:25},(_,i)=>i),mod=x=>(x%5+5)%5;
const nm=(u,v)=>mod((u%5-v%5)**2+2*((u/5|0)-(v/5|0))**2);
const pop=m=>{m-=m>>>1&0x55555555;m=(m&0x33333333)+(m>>>2&0x33333333);return ((m+(m>>>4)&0x0f0f0f0f)*0x01010101)>>>24;};
function mixedMax(){const result=Array.from({length:4},()=>Array(26).fill(0));
for(let H=1;H<15;H++){const b=pop(H),adj=V.map(p=>V.reduce((m,q)=>m|((p===q||H&1<<(nm(p,q)-1))?1<<q:0),0));
 function visit(next,T,r){result[b][r]=Math.max(result[b][r],pop(T));for(let x=T&next;x;x&=x-1){const bit=x&-x,i=31-Math.clz32(bit);visit((x^bit),T&adj[i],r+1);}}
 visit(0x1fffffe,adj[0],1);
}return result;}
console.log(JSON.stringify(mixedMax().slice(1).map(row=>row.slice(1)),null,2));
