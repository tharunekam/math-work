// Independent multiplication by t in F3[t]/(t^4+t-1).
// Run node seven_subgroup_witness.js. Site code is 81*x+y.
const mod=x=>((x%3)+3)%3;
const dec=x=>Array.from({length:4},(_,i)=>Math.floor(x/3**i)%3);
const enc=v=>v.reduce((a,x,i)=>a+mod(x)*3**i,0);
const add=(a,b)=>enc(dec(a).map((x,i)=>x+dec(b)[i]));
const sub=(a,b)=>enc(dec(a).map((x,i)=>x-dec(b)[i]));
function shift(a){const [a0,a1,a2,a3]=dec(a);return enc([a3,a0-a3,a1,a2]);}
function mul(a,b){let r=0;for(const c of dec(b)){for(let i=0;i<c;i++)r=add(r,a);a=shift(a);}return r;}
function pow(a,n){let r=1;while(n-- >0)r=mul(r,a);return r;}
const examples=[
[0,82,564,1318,3162,4361,4525,4635,5197,5279,6032,6232,6314,6406,6488],
[0,82,762,1318,1597,2682,2846,3162,3444,4361,4635,4717,4799,6032,6232,6314,6406]];
const expected=[[16,16,16,16,16,8,17],[21,18,19,23,23,12,20]];
const palette=[1,2,42,43,75,76,77];
for(const d of palette)if(pow(d,8)!==1)throw Error('not in F9');
for(let t=0;t<examples.length;t++){
 const a=examples[t],n=a.length,counts=Array(7).fill(0);
 if(new Set(a).size!==n)throw Error('repeat vertex');
 for(let i=0;i<n;i++)for(let j=0;j<i;j++){
  const d=mul(sub(Math.floor(a[i]/81),Math.floor(a[j]/81)),sub(a[i]%81,a[j]%81));
  const k=palette.indexOf(d);if(k<0)throw Error('unlisted norm');
  counts[k]++;
 }
 if(counts.some((x,i)=>x!==expected[t][i]))throw Error('histogram mismatch');
 const rare=counts.filter(x=>x>0&&x<=n).length;
 const cap=counts.reduce((s,x)=>s+Math.floor(x/(n+1)),0);
 if(rare!==1||cap!==6)throw Error('wrong obstruction');
 console.log(JSON.stringify({n,counts,rare,capacity:cap,edges:counts.reduce((x,y)=>x+y,0)}));
}
