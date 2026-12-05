import { readFileSync } from "node:fs";
function verifyPacket(packet){
  const power = (x,k)=>x**BigInt(k);
  function scaled(s,d){
    const [n,b="1"]=s.split("/");
    const top=BigInt(n)*d, bot=BigInt(b);
    if(top%bot!==0n)throw Error("not an integer coefficient");
    return top/bot;
  }
  function horner(p,x){return p.reduceRight((acc,v)=>acc*x+v,0n)}
  function bivariate(p,t,x){return horner(p.map(v=>horner(v,x)),t)}
  const results=[];
  for(let k=0;k<packet.length;k++){
    const a=packet[k],D=BigInt(a.bound.D),m=a.bound.n,r=a.bound.d;
    const Q=a.qr.map(p=>p.map(z=>scaled(z,D)));
    const R=a.res.map(p=>p.map(z=>scaled(z,D*D)));
    const l=R.at(-1);
    let checks=0;
    for(let i=0;i<=2*m;i++)for(let j=-3;j<=3;j++){
      const t=BigInt(i),delta=BigInt(j);
      const center=[t,4n*t+1n,(16n*t*t+20n*t+5n)*(144n*t**3n+276n*t*t+157n*t+24n)][k];
      const x=center+delta,b=12n*t+7n,c=12n*t*t+19n*t+8n;
      const f=(1n+x)*(1n+b*x)*(1n+c*x);
      if(D*D*f!==bivariate(Q,t,delta)**2n+bivariate(R,t,delta))throw Error("polynomial identity");
      checks++;
    }
    if(Q.length!==m+1||R.length!==m||l.length!==r+1)throw Error("incorrect degrees");
    for(let j=0;j<=m;j++)if(Q[j].length>m-j+1)throw Error("degree in delta of Q");
    for(let j=0;j<m;j++)if(R[j].length>r+m-j)throw Error("degree in delta of R");
    let [cn,cd="1"]=a.bound.leading_lower.split("/");cn=BigInt(cn);cd=BigInt(cd);
    const abs=n=>n<0n?-n:n, sum=p=>p.reduce((s,v)=>s+abs(v),0n);
    for(let v=-127;v<=127;v++)if(v){
      if(abs(horner(l,BigInt(v)))*cd<cn*D*D*power(1n+BigInt(Math.abs(v)),r))throw Error("finite leading gap");
    }
    if(sum(l.slice(0,-1))>64n*abs(l[r])||abs(l[r])*cd<cn*D*D*(2n**BigInt(r+1)))throw Error("infinite leading gap");
    const lead=Q[m][0],k1=BigInt(a.bound.k1),k2=BigInt(a.bound.k2),k3=BigInt(a.bound.k3);
    if(2n*sum(Q.slice(0,-1).flat())>k1*lead)throw Error("first margin");
    if(2n*sum(R.slice(0,-1).flat())*cd>k2*cn*D*D)throw Error("second margin");
    if(2n*sum(R.flat())>k3*lead)throw Error("third margin");
    results.push({m,r,interpolation_checks:checks,finite_leading_checks:254});
  }
  return results;
}

const packet=JSON.parse(readFileSync(new URL("./moving-gap-polynomials.json",import.meta.url),"utf8"));
console.log(JSON.stringify(verifyPacket(packet),null,2));
