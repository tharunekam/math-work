module.exports=function counting(n,energy,prefix=[]){
const m=n-1,r=Math.min(m,Math.floor(Math.sqrt(energy))),w=2*r+1,top=1<<(w-1),bits=(1<<w)-1;if(w>=31)throw Error('window exceeds bit representation');let mask=0;for(let j=0;j<w;j++)if(1-r+j<1||1-r+j>m)mask|=1<<j;let cur=new Map([[mask*(energy+1),1n]]);
for(let i=1;i<=m;i++){const next=new Map();for(const [key,mass]of cur){const spent=key%(energy+1),taken=(key-spent)/(energy+1);const lo=Math.max(1,i-r),hi=Math.min(i+r,m);for(let j=lo;j<=hi;j++){if(i<=prefix.length&&j!==prefix[i-1])continue;const d=j-i,b=1<<(d+r),e=spent+d*d;if(e>energy||b&taken||!((taken|b)&1))continue;const state=(((taken|b)>>1)|(i+1+r>m?top:0))*(energy+1)+e;next.set(state,(next.get(state)||0n)+mass);}}cur=next;}
return String(cur.get(bits*(energy+1)+energy)||0n);
};