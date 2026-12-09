const norm=(x,m)=>(x%m+m)%m;
const vec=(n=0n)=>[n,0n,0n,0n,0n];
const plus=(x,y)=>x.map((z,i)=>z+y[i]);
const scale=(c,x)=>x.map(t=>c*t);
const times=(x,y,a)=>{const t=Array(9).fill(0n);for(let i=0;i<5;i++)for(let j=0;j<5;j++)t[i+j]+=x[i]*y[j];for(let i=8;i>=5;i--)t[i-5]+=a*t[i];return t.slice(0,5)};
const pow=(x,n,a)=>{let y=vec(1n);for(let i=0;i<n;i++)y=times(y,x,a);return y};
const poly=(cs,x,a)=>cs.reduceRight((v,c)=>plus(times(v,x,a),c),vec());
const beta=[0n,1n,0n,0n,0n];
const checked=(yes,msg)=>{if(!yes)throw Error(msg)};
function run(){
  let tests=0,fieldDigits=0,integralDigits=0;
  for (const Y of [-56n,-44n,-42n,-41n,-38n,-37n,-34n,-33n,-31n,6n,8n,9n,12n,13n,16n,17n,19n]) {
    const a=-12n*Y;
    checked([11n,21n].includes(norm(Y**4n,25n)),"source class");
    const inv=[0n,1n,3n,2n,4n][Number(norm(a,5n))];
    for(let k=-12n;k<=12n;k++){
      const F=[vec(125n*k*k),vec(-a),vec(),vec(50n*k),vec(),vec(),vec(1n)];
      const b2=pow(beta,2,a),b3=pow(beta,3,a),b4=pow(beta,4,a);
      const G=[plus(scale(2n*k,b3),vec(5n*k*k)),plus(vec(a),scale(30n*k,b2)),plus(scale(15n,b4),scale(150n*k,beta)),plus(scale(100n,b3),vec(250n*k)),scale(375n,b2),scale(750n,beta),vec(625n)];
      let s=vec(),r0=0n,m=1n;
      for(let n=0;n<10;n++){
        const g=poly(G,s,a);
        checked(g.every(x=>x%m===0n),"bad extension precision");
        const r=plus(beta,scale(5n,s));
        const fAtR=poly(F,r,a);
        checked(fAtR.every((x,i)=>x===25n*g[i]),"Taylor identity");
        s=plus(s,scale(m,g.map(c=>norm(-inv*(c/m),5n))));
        const f0=r0**6n+50n*k*r0**3n-a*r0+125n*k*k;
        checked(f0%m===0n,"bad rational precision");
        r0+=m*norm(inv*(f0/m),5n);
        m*=5n;
        checked(poly(G,s,a).every(x=>x%m===0n),"quintic-field lifting step");
        checked((r0**6n+50n*k*r0**3n-a*r0+125n*k*k)%m===0n,"linear-root lifting step");
        integralDigits++;fieldDigits++;
      }
      checked(r0%125n===0n,"exceptional root not in 125Z5");
      const q=[r0**5n+50n*k*r0**2n-a,r0**4n+50n*k*r0,r0**3n+50n*k,r0**2n,r0,1n];
      checked(q.every((v,i)=>norm(v-([-a,0n,0n,0n,0n,1n][i]),25n)===0n),"mod25 factor");
      const qa=q.reduceRight((v,c)=>v*a+c,0n);
      checked(qa%5n===0n&&qa%25n!==0n,"translated constant");
      tests++;
    }
  }
  console.log(JSON.stringify({cases:tests,linear_root_lifts:integralDigits,degree_five_ring_lifts:fieldDigits,precision:"5^10",all_passed:true}));
}
run();
