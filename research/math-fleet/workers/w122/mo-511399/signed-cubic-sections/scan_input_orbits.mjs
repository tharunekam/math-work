function primes(n){const a=new Uint8Array(n+1),r=[];for(let i=2;i<=n;i++)if(!a[i]){r.push(i);for(let j=i*i;j<=n;j+=i)a[j]=1}return r}
function mmul(a,b,p){return [(a[0]*b[0]+33*a[1]*b[1])%p,(a[0]*b[1]+a[1]*b[0])%p]}
function mpow(n,p){let b=[1057%p,184%p],r=[1,0];for(;n;n=Math.floor(n/2)){if(n%2)r=mmul(r,b,p);b=mmul(b,b,p)}return r}
function pp(n,p){let [u,v]=mpow(n,p);return u===1&&v===0}
function period(n,p){let d=n;if(!pp(n,p))return 0;for(let q of primes(Math.ceil(Math.sqrt(n))+2)){while(d%q===0&&pp(d/q,p))d/=q}return pp(1,p)?1:d}

const seeds=[[4,27],[47,274]];
const stages=[1,2,6,12,60,120,360,2520];
function orbit(p,n,seed){
  let [t,s]=seed.map(z=>z%p),start=[t,s],a=[];
  for(let i=0;i<n;i++){
    const b=(12*t+7)%p,c=((b*(t+1))%p+1)%p;
    a.push([b,c]);
    [t,s]=[(1057*t+184*s+736)%p,(6072*t+1057*s+4232)%p];
  }
  if(t!==start[0]||s!==start[1])throw Error("unclosed orbit "+p+" "+n);
  return a;
}
function observedPeriod(p,limit){
  let [t,s]=seeds[0].map(z=>z%p), [a,b]=seeds[1].map(z=>z%p);
  for(let i=1;i<=limit;i++){
    [t,s]=[(1057*t+184*s+736)%p,(6072*t+1057*s+4232)%p];
    [a,b]=[(1057*a+184*b+736)%p,(6072*a+1057*b+4232)%p];
    if(t===4%p&&s===27%p&&a===47%p&&b===274%p)return i;
  }
  return 0;
}
function build(st,pmax){
  let all=primes(pmax).filter(p=>p>11).map(p=>[p,0]), extra=[8,9,16,25,27,32,49,64,81,121,125,128,169,243,256,289,343,361,512,625,729,1024];
  for(const p of extra){let n=observedPeriod(p,4000);if(n)all.push([p,n])}
  let prev=0;
  return st.map(m=>{
    let cur=[];
    for(const pair of all){let [p,n]=pair;if(n===-1)continue;
      if(n===0){if(!pp(m,p))continue;n=period(m,p)}else if(m%n!==0)continue;
      let sq=new Uint8Array(p);for(let i=0;i<=p/2;i++)sq[i*i%p]=1;if(p===2)sq[1]=1;
      const o=seeds.map(seed=>orbit(p,n,seed));
      const cache=(p*n<=45000)?o.map(a=>{
        let row=new Uint8Array(p*n);for(let x=0;x<p;x++)for(let j=0;j<n;j++){
          let [b,c]=a[j];row[x*n+j]=sq[((1+x)*((1+b*x)%p)%p)*((1+c*x)%p)%p];
        }return row;
      }):null;
      cur.push({p,n,sq,o,cache});pair[1]=-1;
    }
    cur.sort((a,b)=>a.p-b.p);
    const stage={m,prev:prev||1,cur};prev=m;return stage;
  });
}
function sieveOne(X,st,stats){
  let allowed=[[0],[0]];
  for(let si=0;si<st.length;si++){
    const {m,prev,cur}=st[si];
    const residues=cur.map(({p})=>typeof X==="bigint"?Number(X%BigInt(p)):X%p);
    for(let f=0;f<2;f++){
      const next=[];
      for(const j0 of allowed[f])for(let j=j0;j<m;j+=prev){
        let ok=true;
        for(let h=0;h<cur.length;h++){
          const {p,n,sq,o,cache}=cur[h],x=residues[h],idx=j%n;
          if(cache){if(cache[f][x*n+idx])continue}
          else{const [b,c]=o[f][idx];
            if(sq[((1+x)*((1+b*x)%p)%p)*((1+c*x)%p)%p])continue}
          ok=false;break;
        }
        if(ok)next.push(j);
      }
      allowed[f]=next;
    }
    if(!allowed[0].length&&!allowed[1].length){stats[si]++;return null}
  }
  return allowed;
}

const lower = Number(process.argv[2] ?? 1000001);
const upper = Number(process.argv[3] ?? 100000000);
if (!Number.isSafeInteger(lower) || !Number.isSafeInteger(upper) ||
    lower < 1 || upper > 100000000 || lower > upper) {
  throw new Error("Expected inclusive input bounds between 1 and 100000000.");
}
const tables = build(stages,80000);
const counts = tables.map(() => 0);
const survivors = [];
for (let x = lower; x <= upper; x++) {
  const classes = sieveOne(x,tables,counts);
  if (classes) survivors.push([x,classes]);
}
console.log(JSON.stringify({lower,upper,counts,survivors},null,2));
