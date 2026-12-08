// Exact divisor-first census, all arithmetic BigInt. Run with Node.js.
function census(){
  const divisors = x => { const a=[]; for(let d=1n;d*d<=x;d++) if(x%d===0n){a.push(d);if(d*d!==x)a.push(x/d)} return a.sort((a,b)=>a<b?-1:a>b?1:0); };
  const rows=[]; let tested=0,integrality=0,nonpositive=0;
  for(let u=2n;u<=100n;u++) for(const s of divisors(u*(u-1n))){
    if(s<5n)continue;
    const t=s+u,r=1n+(s-1n)*t;
    if(r*t%s!==0n)throw Error("residue divisibility");
    const p=r*t/s;
    tested+=Number(s-4n);
    const ks=divisors(s*(s-1n)).filter(k=>k>=3n&&k<=s-2n);
    integrality+=Number(s-4n)-ks.length;
    for(const k of ks){
      const m=1n+(k-1n)*s,v=1n+(k-1n)*r;
      if(m*s%k||v*r%k||v*p%m){integrality++;continue;}
      const E=p-m*s/k-m*u;
      if(E<=0n){nonpositive++;continue;}
      if(u<k*(k-3n)+2n)throw Error("analytic bound");
      const h=k-1n,R=r-m,a=((t-m)%h+h)%h;
      const min=s+1n<2n*k-1n?s+1n:2n*k-1n;
      const floor=(x,y)=>x>=0n?x/y:-((-x+y-1n)/y);
      const j=a+h*floor(E*s-a*R,h*R);
      const eligible=E>=min&&E>=1n+s*((a||h)-1n)&&E*s>=a*R&&E*(E-1n)>=(2n*j+h-1n)*E*s-j*(j+h)*R;
      rows.push([u,k,s,t,m,v,E,eligible?1n:0n]);
    }
  }
  rows.sort((a,b)=>{for(let i=0;i<a.length;i++)if(a[i]!==b[i])return a[i]<b[i]?-1:1;return 0});
  const minima={}; for(const row of rows)if(!minima[String(row[1])])minima[String(row[1])]=row.map(String);
  const output={tested,integrality,nonpositive,positive:rows.length,stronger:rows.filter(r=>r[7]===1n).length,minima};
  if(JSON.stringify(Object.values(minima).map(r=>Number(r[0])))!=="[5,17,24,37,71,97]"||rows.length!==237||tested!==828432||integrality!==828074||nonpositive!==121||output.stronger!==237)throw Error("independent census mismatch");
  return {output,serialized:rows.map(row=>row.join(",")).join("\n")+"\n"};
}
const result=census();
console.log(JSON.stringify(result.output));
console.log(require("node:crypto").createHash("sha256").update(result.serialized).digest("hex"));
