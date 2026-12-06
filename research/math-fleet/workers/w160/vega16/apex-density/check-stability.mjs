// Node.js standard library. Exact signed integer arithmetic throughout.
import fs from 'node:fs';
const c=JSON.parse(fs.readFileSync(new URL('minimum-exact.json',import.meta.url),'utf8'));
function gramCheck(c){const U=c.upper.map(BigInt),V=U.map((_,i)=>i),D=BigInt(c.low.denominator),norm=U.reduce((s,x)=>s+x*x,0n);
const m=V.map(i=>V.map(j=>-D*(900n*BigInt(i===j)-30n*(U[i]+U[j])+norm)));
for(const [a,b,val] of c.low.terms)if(a===b){
 if(a<47)throw Error('unexpected non-signed square');
 for(const p of c.permutations){const row=p.map(i=>BigInt(c.low.signed_rows[a-47][i]));for(const i of V)for(const j of V)m[i][j]+=378000n*BigInt(val)*row[i]*row[j];}
}
if(!m.every(r=>r.reduce((s,x,j)=>s+x*U[j],0n)===0n))throw Error('kernel');
const b=m.slice(0,15).map(r=>r.slice(0,15)), minors=[];let d=1n;
for(let k=0;k<15;k++){let p=b[k][k];if(p<=0n)throw Error('not positive');minors.push(p);
for(let i=k+1;i<15;i++)for(let j=k+1;j<15;j++){const n=p*b[i][j]-b[i][k]*b[k][j];if(n%d!==0n)throw Error('fraction');b[i][j]=n/d;}d=p;}
if((BigInt(c.high.lower_numerator)*150n-37n*BigInt(c.high.denominator))*210n<=300n*BigInt(c.high.denominator))throw Error('high bound');
return {stability_coefficient:'1/210',matrix_scale:String(900n*210n*D),kernel_residual_count:16,positive_leading_minors:minors.map(String),leading_minor_digits:minors.map(x=>String(x).length),high_comparison:'212450904/800000000 > 37/150 + 2/210'};}
console.log(JSON.stringify(gramCheck(c),null,2));
