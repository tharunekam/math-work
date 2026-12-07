// Recompute the four complete first-arm tables and the exact even divisor.
const mod=(j,m)=>(j%m+m)%m;
const exceptional=[[2,-4],[-4,2],[3,-4],[-4,3],[-2,4],[4,-2],[-3,4],[4,-3]].map(r=>r.map(j=>mod(72*j,80)));
function mul(a,b) {
 const z=Array(7).fill(0);
 for(let i=0;i<4;i++)for(let j=0;j<4;j++)z[i+j]+=a[i]*b[j];
 for(let i=6;i>=4;i--)for(let k=1;k<=4;k++)z[i-k]-=z[i];
 return z.slice(0,4).map(n=>mod(n,3));
}
export function receipt(){
 const ps=[[1,0,0,0]],g=[2,1,0,0];for(let k=1;k<80;k++)ps.push(mul(ps[k-1],g));
 const table=new Map(ps.map((a,i)=>[a.join(','),i]));
 if(table.size!==80||mul(ps[79],g).join(',')!=='1,0,0,0')throw Error('power chart');
 const sub=ps.map(a=>table.get(a.map((v,i)=>mod((i===0?1:0)-v,3)).join(','))??80);
 const options=b=>[(80-b)%80,...exceptional.filter(([x])=>x===b).map(([,q])=>q)];
 const pure=(r,q)=>(r+q)%80===0||exceptional.some(([a,b])=>a===r&&b===q);
 const first=[1,2,3,4].map(j=>{let left=mod(-72*j,80),right=mod(72*(5-j),80);
   let candidates=[...new Set([...options(left),...options(right)])];
   return {j,left,right,candidates,accepted:candidates.filter(q=>q&&(pure(left,q)||sub[q]===left)&&(pure(right,q)||sub[q]===right))};});
 if(first.some(r=>r.accepted.length))throw Error('unexpected continuation');
 const conv=(a,b)=>Array.from({length:a.length+b.length-1},(_,k)=>a.reduce((v,x,i)=>v+x*(b[k-i]??0),0));
 const p=conv([1,-1,1],[1,-1,1]),fourth=conv(p,p),phi24=[1,0,0,0,-1,0,0,0,1];
 const quotient=fourth.map((v,i)=>(v-phi24[i])/2);
 if(quotient.some(z=>!Number.isInteger(z)))throw Error('parity');
 return {first,phi6Fourth:fourth,phi24,integerQuotientByTwo:quotient};
}
