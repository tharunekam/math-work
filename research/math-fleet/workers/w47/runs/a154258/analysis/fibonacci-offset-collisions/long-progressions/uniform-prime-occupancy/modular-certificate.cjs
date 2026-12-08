function check(w,k,L){const pts=[[1n,0n],[0n,1n]];while(pts.length<w){let [a,b]=pts.at(-1),[c,d]=pts.at(-2);pts.push([L*a+c,L*b+d])}
function gcd(a,b){while(b)[a,b]=[b,a%b];return a}const count={},bad=[];function visit(ids,next){if(ids.length==k){let ds=ids.slice(1).map(i=>pts[i].map((a,j)=>a-pts[ids[0]][j]));let g=0n;for(let i=0;i<ds.length;i++)for(let j=0;j<i;j++){let x=ds[i][0]*ds[j][1]-ds[j][0]*ds[i][1];g=gcd(g,x<0n?-x:x)}count[g]=(count[g]||0)+1;if(!g||(g&(g-1n)))bad.push([ids,String(g)]);return}for(let i=next;i<=w-k+ids.length;i++)visit([...ids,i],i+1)}visit([],0);return {w,k,recurrence:String(L),count,bad:bad.slice(0,4)}}
function residueTable(d) {
 const fib=[0,1%d];let period;
 for(;;){fib.push((fib.at(-1)+fib.at(-2))%d);if(fib.at(-2)===0 && fib.at(-1)===1%d){period=fib.length-2;break}}
 const n=period%3===0?period:3*period,counts=Array(d).fill(0);
 for(let i=0;i<n;i++)for(let j=0;j<n;j++)if(i%3||j%3)counts[(fib[i%period]+fib[j%period]**2)%d]++;
 return {d,period,joint_period:n,eligible_pairs:counts,coefficient_denominator:2*n*n};
}
const rows=[check(16,7,1n),check(16,7,4n)];
if(rows.some(r=>r.bad.length||Object.values(r.count).reduce((a,b)=>a+b,0)!==11440))throw Error("unproved minor certificate");
const periodic=[1,2,3,4,6,8,9,12].map(residueTable);
console.log(JSON.stringify({rows,periodic},null,2));
