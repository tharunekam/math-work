// Integer coefficient certificates for the row {0,1,4,14}.
function norm(a){while(a.length&&a[a.length-1]===0n)a.pop();return a;}
function add(a,b){return norm(Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]||0n)+(b[i]||0n)));}
const sub=(a,b)=>add(a,b.map(x=>-x));
const shift=a=>a.length?[0n,...a]:[];
// In Z[t][X]/(X^3+X^2+X-t), multiplying a+bX+cX^2 by X gives ct+(a-c)X+(b-c)X^2.
let value=[[1n],[],[]],sum=[[],[],[]];
for(let i=0;i<14;i++){
  sum=sum.map((a,j)=>add(a,value[j]));
  value=[shift(value[2]),sub(value[0],value[2]),sub(value[1],value[2])];
}
const same=(a,b)=>a.length===b.length&&a.every((x,i)=>x===b[i]);
if(!same(sum[1],[1n,4n,9n,6n,1n])||!same(sum[2],[0n,0n,3n,3n]))throw Error('wrong reduced coefficients');
const row=[0,1,4,14],sums=new Set;
for(let a=0;a<4;a++)for(let b=a;b<4;b++)for(let c=b;c<4;c++)sums.add(row[a]+row[b]+row[c]);
if(sums.size!==20)throw Error('B3 collision');
const residue=Array(14).fill(0);residue[13]=1;residue[0]=-1;
// Verify t^13-1 vanishes modulo 3 and t^4+t+1.
for(let j=residue.length-1;j>=4;j--){
  const a=residue[j];residue[j]=0;residue[j-3]-=a;residue[j-4]-=a;
}
if(residue.some(x=>x%3!==0))throw Error('wrong characteristic-three identity');
console.log(JSON.stringify({row,unordered_triple_sums:[...sums].sort((a,b)=>a-b),
  basis:'1,X,X^2; X^3=t-X^2-X',R14_coefficients_constant_to_leading:sum.map(s=>s.map(Number)),
  t13_minus_one_remainder_mod_t4_plus_t_plus_one:residue.slice(0,4)},null,2));
