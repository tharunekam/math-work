// Conditional W102 q84 last mixed residual row; see Q84-LAST-MIXED.md.
function lastQuotient(){
 const P=[];for(let n=1;n<81;n++){let v=Array.from({length:4},(_,i)=>Math.floor(n/3**i)%3);if(v.find(x=>x!==0)===1)P.push(v)}
 const id=v=>P.findIndex(w=>v.every((x,i)=>x===w[i]));const H=P.map(v=>P.reduce((m,w,i)=>v.reduce((s,x,j)=>s+x*w[j],0)%3===0?m|(1n<<BigInt(i)):m,0n));
 const pop=x=>{let n=0;while(x){n++;x&=x-1n}return n};
 if(P.length!==40||H.some(h=>pop(h)!==13))throw Error("projective hyperplanes");
 let d=[[1,0,0,0],[0,1,0,0],[0,0,1,0]].map(id),C=P.map((_,i)=>i).filter(i=>!d.includes(i)),inside=C.filter(i=>P[i][3]===0),normal=id([0,0,0,1]),base=d.reduce((s,i)=>s^H[i],(1n<<40n)-1n),row={total:0,centre:0,ray:0,collision:0,patterns:{}};
 function go(c,k,start,s){if(k===0){row.total++;if(pop(s)!==28)return;row.centre++;let q=d.map(i=>pop(s&H[i]));if(!q.every(x=>x===6||x===8))return;row.ray++;let candidates=P.map((_,i)=>i).filter(i=>(s&(1n<<BigInt(i)))===0&&d.every((j,k)=>((H[j]&(1n<<BigInt(i)))!==0n)===(q[k]===6)));if(candidates.length){row.collision++;let key=q.join(",");row.patterns[key]=(row.patterns[key]||0)+1}return;}for(let j=start;j<=c.length-k;j++)go(c,k-1,j+1,s^H[c[j]])}
 for(let k of [1,3,5]){go(inside,k,0,base);go(C.filter(i=>i!==normal),k-1,0,base^H[normal])}return row;
}
const result=lastQuotient();console.log(JSON.stringify(result,null,2));if(result.total!==59918||result.centre!==1214||result.ray!==248||result.collision!==248)throw Error('quotient regression mismatch');
