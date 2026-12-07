function hyperplaneCase(C,rep) {
  function pop(x){x-=((x>>>1)&0x55555555);x=(x&0x33333333)+((x>>>2)&0x33333333);return (((x+(x>>>4))&0x0f0f0f0f)*0x01010101)>>>24}
  const mask=B=>B.reduce((m,x)=>m|1<<x,0);const Bs=rep.blocks.map(mask);
  const pairs=new Set();for(const B of rep.blocks)for(let i=0;i<4;i++)for(let j=i+1;j<4;j++)pairs.add(32*B[i]+B[j]);
  let tri=0;for(let a=0;a<32;a++)for(let b=a+1;b<32;b++)for(let c=b+1;c<32;c++)if(!pairs.has(32*a+b)&&!pairs.has(32*a+c)&&!pairs.has(32*b+c))tri++;
  let nodes=0;const caps=Array(19).fill(0),counts=Array(19).fill(0);
  function search(Y,N){
    nodes++;
    for(;;){
      const oldY=Y,oldN=N;
      for(const B of Bs) {
        const inside=pop(Y&B);if(inside===3){if(B&N)return;Y|=B}
        else if(inside===2&&pop(N&B)===1)N|=B&~(Y|N);
      }
      if(oldY===Y&&oldN===N)break;
    }
    const n=pop(Y);if(n>18||pop(N)>24)return;
    const available=~(Y|N);
    if(available){const b=available&-available;search(Y|b,N);search(Y,N|b);return}
    const contained=Bs.filter(B=>(Y&B)===B);if(contained.length!==n-8)return;
    counts[n]++;
    if(n<10){caps[n]=729;return}
    let mult=3;for(let k=0;k<contained.length;k++)for(let j=k+1;j<contained.length;j++)if(!(contained[k]&contained[j]))mult=1;
    caps[n]=Math.min(729,caps[n]+mult);
  }
  search(0,0);
  const binom=n=>[1,n,n*(n-1)/2,n*(n-1)*(n-2)/6],rhs=[729,32*243,496*81,4960*27];
  const vars=[...Array.from({length:11},(_,i)=>binom(8+i)),[0,0,0,1],...[0,1,2,3].map(i=>[0,1,2,3].map(j=>+(i===j)))];
  const det=([a,b,c],[d,e,f],[g,h,i])=>a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g);
  const gcd=(a,b)=>b?gcd(b,a%b):a;
  let best;
  for(let i=0;i<vars.length;i++)for(let j=i+1;j<vars.length;j++)for(let k=j+1;k<vars.length;k++) {
    const w=[0,1,2,3].map(h=>(h%2?-1:1)*det(...[i,j,k].map(z=>vars[z].filter((_,q)=>q!==h))));
    const norm=w.reduce((g,x)=>gcd(g,Math.abs(x)),0);if(!norm)continue;
    for(const s of [-1,1]){
      const z=w.map(x=>s*x/norm);
      const dot=(a,b)=>a.reduce((u,x,i)=>u+x*b[i],0);
      const needed=dot(z,rhs)-27*tri*Math.max(z[3],0);
      const possible=caps.reduce((a,cap,n)=>a+cap*Math.max(0,dot(z,binom(n))),0);
      if(needed>possible&&(!best||z.reduce((a,b)=>a+Math.abs(b),0)<best.coefficients.reduce((a,b)=>a+Math.abs(b),0)))best={coefficients:z,needed,possible};
    }
  }
  return {nodes,covered_pairs:pairs.size,uncovered_triangles:tri,valid_chart_counts:counts,chart_caps:caps,certificate:best||null};
}
import {readFileSync} from 'node:fs';
const [cat, a, b, first, last]=process.argv.slice(2);
const C=JSON.parse(readFileSync(cat,'utf8')).find(d=>d.action===Number(a)&&d.square===Number(b));
if(!C)throw Error('unknown presentation');
const start=Number(first??0),stop=Number(last??(C.number_classes-1));
if(!Number.isInteger(start)||!Number.isInteger(stop)||start<0||start>stop||stop>=C.number_classes)throw Error('bad inclusive range');
const out=[];
for(let i=start;i<=stop;i++)out.push({class:i,...hyperplaneCase(C,C.representatives[i])});
console.log(JSON.stringify(out,null,2));
