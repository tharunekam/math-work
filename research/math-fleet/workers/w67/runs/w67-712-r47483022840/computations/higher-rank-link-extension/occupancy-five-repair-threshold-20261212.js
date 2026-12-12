// Run with node. Exact combinatorial regression for five repair sets.
const pop=x=>{let n=0;while(x){x&=x-1;n++}return n},ts=Array.from({length:32},(_,i)=>i).filter(i=>pop(i)===3);
let count=0,cls={};for(let mask=0;mask<1<<ts.length;mask++){let a=ts.filter((_,i)=>mask>>i&1);if(a.some(x=>a.some(y=>(x|y)===31)))continue;count++;let k=a.length;cls[k]=(cls[k]||0)+1;if(k>=3){let u=a.reduce((x,y)=>x|y,0),i=a.reduce((x,y)=>x&y,31);if(!(pop(i)>=2||pop(u)<=4))throw Error("classification")}}
const blocks={0:[],1:[7,8,16],2:[5,12,10,18,17],3:[7,12,12,9,17,18,18],4:[7,11,12,12,12,17,17,18,18]};
let checks=0,witnesses=0;for(let r=3;r<=80;r++){let q=Math.ceil(9*r/4),a=Array.from({length:Math.floor(r/4)},()=>blocks[4]).flat().concat(blocks[r%4]);if(a.length!==q)throw Error("size");for(let j=0;j<5;j++)if(a.filter(x=>x>>j&1).length!==r)throw Error("degree "+r+" "+j);for(let i=0;i<q;i++)for(let j=i+1;j<q;j++){checks++;if((a[i]|a[j])===31)throw Error("cover")};witnesses++}
console.log(JSON.stringify({tripleFamilies:count,cls,witnesses,checks,blocks},null,2));
