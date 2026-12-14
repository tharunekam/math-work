function primary() {
  const center=1n<<78n, bound=318665857834031151167461n, W=1024;
  const primes=[];for(let q=2;q<=4093;q++){if(primes.every(p=>p*p>q||q%p!==0))primes.push(q)}
  const f=[0n,1n];while(f.at(-1)<=bound){f.push(f.at(-1)+f.at(-2))}
  const c=[1n];for(let j=0;c.at(-1)<=bound;j++)c.push(c[j]*BigInt(4*j+2)/BigInt(j+2));
  const shifts=new Map();let next=bound+1n,prev=0n;
  for(let i=2;i<f.length;i++)for(let j=1;j<c.length;j++){let s=f[i]+c[j];if(s+3n<=center){if(s>prev)prev=s;shifts.set(s,(shifts.get(s)||0)+1)}else if(s<next)next=s}
  const low=prev+4094n,high=next+2n<bound-1n?next+2n:bound-1n;
  if(!(low<=center&&center<=high))throw Error("not a plateau");
  const vals=[...shifts.keys()].sort((a,b)=>a<b?-1:a>b?1:0),weights=vals.map(x=>shifts.get(x));
  const wheel=primes.filter(p=>p<=59),late=primes.filter(p=>p>59);
  let m=1n, beams=[{r:0n,ids:vals.map((_,i)=>i)}],stats=[];
  for(const p of wheel){
    const P=BigInt(p),mm=Number(m%P),res=vals.map(x=>Number(x%P));let candidates=[];
    for(let b=0;b<beams.length;b++){
      const x=beams[b],counts=new Int32Array(p);for(const k of x.ids)counts[res[k]]++;
      const rr=Number(x.r%P);
      for(let j=0;j<p;j++){const a=(rr+j*mm)%p;const r=x.r+BigInt(j)*m;candidates.push({b,r,a,size:x.ids.length-counts[a]})}
    }
    m*=P;
    candidates.sort((a,b)=>a.size-b.size||(a.r<b.r?-1:a.r>b.r?1:0));
    const picked=[[],[]];for(const x of candidates){let a=Number(x.r&1n);if(picked[a].length<W){picked[a].push({r:x.r,ids:beams[x.b].ids.filter(k=>res[k]!==x.a)})}if(picked[0].length===W&&picked[1].length===W)break}
    beams=picked.flat();stats.push([p,beams.length,Math.min(...beams.map(b=>b.ids.length)),Math.max(...beams.map(b=>b.ids.length))]);
  }
  const small=late.filter(p=>p<=257).map(p=>[BigInt(p),vals.map(x=>Number(x%BigInt(p)))]);
  function pow(a,e,n){let r=1n;for(;e>0n;e>>=1n){if(e&1n)r=r*a%n;a=a*a%n}return r}
  function mr(n){if(n<3n||!(n&1n))return n===2n;let d=n-1n,k=0;while(!(d&1n)){d>>=1n;k++}for(const a of [2n,3n,5n,7n,11n,13n,17n,19n,23n,29n,31n,37n]){if(a>=n)continue;let x=pow(a,d,n);if(x===1n||x===n-1n)continue;let pass=false;for(let j=1;j<k;j++){x=x*x%n;if(x===n-1n){pass=true;break}}if(!pass)return false}return true}
  let rows=[],classes=[],tests=0;
  for(const b of beams){let n=b.r+(low-b.r+m-1n)/m*m;if(n<low||n>=low+m)throw Error("lift");classes.push([b.r.toString(),b.ids.length]);for(;n<=high;n+=m){const nr=small.map(([p])=>Number(n%p));let hit=[],count=0;for(const i of b.ids){if(small.some((v,j)=>v[1][i]===nr[j]))continue;tests++;if(mr(n-vals[i])){hit.push(vals[i].toString());count+=weights[i]}}rows.push([n.toString(),hit.length,count,hit])}}
  rows.sort((a,b)=>BigInt(a[0])<BigInt(b[0])?-1:1);classes.sort((a,b)=>BigInt(a[0])<BigInt(b[0])?-1:1);
  return {low:low.toString(),high:high.toString(),center:center.toString(),previous:prev.toString(),next:next.toString(),modulus:m.toString(),width:W,classes,stats,rows,tests,distinct:vals.length,indexed:weights.reduce((a,b)=>a+b,0)};
}
const result=primary(); console.log(JSON.stringify(result));
