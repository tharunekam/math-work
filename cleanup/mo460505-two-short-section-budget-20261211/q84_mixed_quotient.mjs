// Conditional W102 q84: parity-reduced normalized quotient census.
function quotient(){
 const P=[];for(let n=1;n<81;n++){const v=Array.from({length:4},(_,i)=>Math.floor(n/3**i)%3);if(v.find(x=>x!==0)===1)P.push(v)}
 const id=v=>P.findIndex(w=>v.every((x,i)=>x===w[i]));
 const H=P.map(v=>P.reduce((m,w,i)=>v.reduce((s,x,j)=>s+x*w[j],0)%3===0?m|(1n<<BigInt(i)):m,0n));
 const pop=x=>{let n=0;while(x){n++;x&=x-1n}return n};
 const full=(1n<<40n)-1n,out=[];
 for(const rank of [3,4]){
  const d=[[1,0,0,0],[0,1,0,0],rank===3?[1,1,0,0]:[0,0,1,0]].map(id),C=P.map((_,i)=>i).filter(i=>!d.includes(i));
  const base=d.reduce((s,i)=>s^H[i],0n),inside=C.filter(i=>P[i].slice(rank-1).every(x=>x===0));
  const normal=id(rank===3?[0,0,1,0]:[0,0,0,1]);
  const counts=[];
  function go(c,n,start,prefix,s){
   if(n===0){let z=counts[counts.length-1];z.total++;const sl=pop(s);
    if(z.centre?sl!==24:sl!==15&&sl!==21)return;z.centrePass++;
    if(d.every((i,j)=>3*pop(s&H[i])+60===(j===2?72:54)+sl))z.rayPass++;return;}
   for(let i=start;i<=c.length-n;i++)go(c,n-1,i+1,[...prefix,c[i]],s^H[c[i]]);
  }
  for(let centre of [false,true])for(let n of centre?[1,3]:[0,2,4]){
   counts.push({centre,n,scope:"inside",total:0,centrePass:0,rayPass:0});go(inside,n,0,[],base^(centre?full:0n));
   if(n>0){counts.push({centre,n,scope:"outside-normalized",total:0,centrePass:0,rayPass:0});go(C.filter(i=>i!==normal),n-1,0,[normal],base^(centre?full:0n)^H[normal]);}
  }
  out.push({rank,dirs:d.map(i=>H[i].toString()),inside:inside.map(i=>H[i].toString()),normal:H[normal].toString(),rest:C.filter(i=>i!==normal).map(i=>H[i].toString()),counts});
 }
 return out;
}
const result=quotient();
if(result.some(x=>x.counts.some(y=>y.rayPass)))throw Error('unexpected quotient survivor');
console.log(JSON.stringify(result,null,2));
