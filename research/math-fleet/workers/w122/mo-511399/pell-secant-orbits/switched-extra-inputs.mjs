function sqrt(n){if(n<2n)return n;let s=1n<<BigInt(Math.ceil(n.toString(2).length/2));for(;;){const z=(s+n/s)>>1n;if(z>=s)return s;s=z;}}
function primes(n){let a=new Uint8Array(n+1),p=[];for(let i=2;i<=n;i++)if(!a[i]){p.push(i);for(let j=i*i;j<=n;j+=i)a[j]=1;}return p;}
const fp=primes(1000000),fc=new Map;function factors(n){if(fc.has(n))return fc.get(n);const key=n,out=[];for(const p of fp){if(p*p>n)break;if(n%p)continue;let q=1,e=0;while(n%p===0){q*=p;e++;n/=p;}out.push([p,e,q]);}if(n>1)out.push([n,1,n]);if(fc.size>60000)fc.clear();fc.set(key,out);return out;}

function positiveInputs(abc,seed,height){
  const co=abc.map(BigInt),[A,B,C]=co,marks=new Set(seed.map(String));
  if((C-A-B)%(A*B)===0n&&(C-A-B)/(A*B)>0n)marks.add(String((C-A-B)/(A*B)));
  const filters=[];
  for(const p of primes(173).filter(p=>p>=5)){
    const abc=co.map(v=>Number(v%BigInt(p))),sq=new Uint8Array(p);for(let j=0;j<p;j++)sq[j*j%p]=1;
    const ok=Array.from({length:p},(_,j)=>sq[abc.reduce((s,a)=>s*(1+a*j)%p,1)]),sum=ok.reduce((s,v)=>s+v,0);if(sum===p)continue;
    const words=new Uint32Array(p);let w=0;for(let j=0;j<32;j++)w|=ok[j%p]<<j;
    for(let j=0;j<p;j++){words[j]=w;w=(w>>>1)|(ok[(j+32)%p]<<31);}filters.push({p,sum,words});
  }
  filters.sort((a,b)=>a.sum*b.p-b.sum*a.p);
  const size=Math.floor(height/32)+1,live=Uint32Array.from({length:size},(_,i)=>i),words=new Uint32Array(size).fill(0xffffffff);let n=size;
  for(const f of filters){let k=0;for(let j=0;j<n;j++){const i=live[j],w=words[i]&f.words[32*i%f.p];if(w){words[i]=w;live[k++]=i;}}n=k;if(!n)break;}
  const prod=x=>co.reduce((s,a)=>s*(1n+a*x),1n);
  for(let j=0;j<n;j++){const i=live[j];let w=words[i];while(w){const bit=w&-w,t=32*i+31-Math.clz32(bit);w^=bit;if(t<1||t>height)continue;const F=prod(BigInt(t));if(sqrt(F)**2n===F)marks.add(String(t));}}
  for(const t of marks){const F=prod(BigInt(t));if(sqrt(F)**2n!==F)throw Error("false input");}
  return [...marks].sort((a,b)=>BigInt(a)<BigInt(b)?-1:1);
}
function growIntegralMarks(abc,initial,maximumRounds=5) {
  const [a,b,c]=abc,S1=a+b+c,S2=a*b+a*c+b*c,S3=a*b*c;
  const points=new Map,added=[],tangents=new Set,chords=new Set;
  function record(x,source) {
    if(x<0n||points.has(x))return;
    const n=(1n+a*x)*(1n+b*x)*(1n+c*x),y=sqrt(n);
    if(y*y!==n)throw Error('Invalid group candidate');
    points.set(x,y);if(source)added.push({x:String(x),y:String(y),source});
  }
  record(0n);for(const value of initial)record(BigInt(value));
  function projected(n,d,source) {
    if(!d)return;
    if(n%d===0n)record(n/d,source);
    for(let i=0;i<3;i++) {
      const h=abc[i],j=abc[(i+1)%3],k=abc[(i+2)%3];
      const m=(h-j-k)*d-j*k*n,q=j*k*(h*n+d);
      if(q&&m%q===0n)record(m/q,[...source,'torsion',i]);
    }
  }
  let round=0;
  for(;round<maximumRounds;round++) {
    const old=[...points];
    for(let i=0;i<old.length;i++){
      const [x,y]=old[i];
      if(!tangents.has(x)){
        tangents.add(x);projected(x,1n,['point',String(x)]);
        const m=3n*S3*x*x+2n*S2*x+S1,d=(2n*y)**2n;
        projected(m*m-(S2+2n*S3*x)*d,S3*d,['double',String(x)]);
      }
      for(let j=i+1;j<old.length;j++){
        const [z,w]=old[j],key=[x,z].join(',');
        if(chords.has(key))continue;
        chords.add(key);const d=(z-x)**2n;
        for(const sign of [-1n,1n]){
          const m=w+sign*y;projected(m*m-(S2+S3*(x+z))*d,S3*d,['chord',String(x),String(z),String(sign)]);
        }
      }
    }
    if(old.length===points.size)break;
  }
  return {stabilized:round<maximumRounds,round,added,marks:[...points.keys()].filter(x=>x>0n).sort((a,b)=>a<b?-1:1).map(String)};
}
function inspectHalves(abc,marks) {
  const [a,b,c]=abc,roots=[a*b,a*c,b*c],S2=roots[0]+roots[1]+roots[2],S3=a*b*c;
  const xs=[0n,...new Set(marks.map(BigInt))],ys=xs.map(x=>sqrt((1n+a*x)*(1n+b*x)*(1n+c*x)));
  const known=new Set(xs),extra=new Map;
  let chords=0,divisible=0,halfCoordinates=0,translatedCoordinates=0;
  function inspect(n,d) {
    if(n<=0n||n%d)return;
    const x=n/d;if(known.has(x)||extra.has(x))return;
    const z=(1n+a*x)*(1n+b*x)*(1n+c*x),y=sqrt(z);
    if(y*y!==z)throw Error('Invalid translated half');
    extra.set(x,[String(x),String(y)]);
  }
  for(let i=0;i<xs.length;i++)for(let j=i+1;j<xs.length;j++){
    const x=xs[i],z=xs[j],delta=x-z,q=delta<0n?-delta:delta,D=q*q;
    if(!D)continue;
    for(const sign of [-1n,1n]){
      chords++;const slope=ys[j]+sign*ys[i],N=slope*slope-(S2+S3*(x+z))*D,R=[];
      for(const root of roots){
        const h=N+root*D;if(h<0n)break;
        const s=sqrt(h);if(s*s!==h)break;R.push(s);
      }
      if(R.length!==3)continue;
      divisible++;const [p,r,s]=R;
      for(const h of [-1n,1n])for(const k of [-1n,1n]){
        halfCoordinates++;
        const t=h*r,w=k*s,K=N+p*t+p*w+t*w,Y=(p+t)*(p+w)*(t+w);
        inspect(K,D*S3);
        for(let l=0;l<xs.length;l++){
          const Xp=S3*xs[l],d=Xp*D-K;if(!d)continue;
          const d2=d*d,offset=((S2+Xp)*D+K)*d2,den=S3*D*d2;
          for(const eps of [-1n,1n]){
            translatedCoordinates++;const rise=S3*ys[l]*q*D+eps*Y;inspect(rise*rise-offset,den);
          }
        }
      }
    }
  }
  return {chords,divisible,halfCoordinates,translatedCoordinates,extra:[...extra.values()]};
}

function scan(r0,r1,steps,limit,window){
 let curves=0,heights=0,cousins=0,verifiedControls=0; const hist={},rich=[];
 for(let rr=r0;rr<=r1;rr+=2){const r=BigInt(rr),h=r*r,D=h+1n,unit=2n*h+1n;
  const branches=[];for(const sign of [-1n,1n]){let a=1n,u=sign,ar=[];for(let n=0;n<=steps+window+1;n++){
    const s=u+2n*r*a;ar.push({x:a*a-1n,s});[a,u]=[unit*a+r*u,4n*D*r*a+unit*u];}branches.push(ar);}
  for(let sign=0;sign<2;sign++)for(let n=1;n<=steps;n++){const {s,x}=branches[sign][n],y=branches[sign][n+1].x,t=s*s;if(t%h!==1n%h)continue;
   const b=(D*t-1n)/h,c=(t-1n)*(t+3n)/(4n*h);if(b<=1n||c<=b||x<=0n)continue;
   const co=[1n,b,c],marks=new Set([String(h),String(x),String(y)]),extras=new Map;
   const F=z=>(1n+z)*(1n+b*z)*(1n+c*z);curves++;
   for(const mark of marks){const z=BigInt(mark);if(sqrt(F(z))**2n!==F(z))throw Error("false seed");verifiedControls++;}
   for(let sg=0;sg<2;sg++)for(let j=Math.max(0,n-window);j<=n+window;j++){const {x:z,s:k}=branches[sg][j];
    for(const d of [z,(k*k-4n*h-1n)%(4n*h)===0n?(k*k-4n*h-1n)/(4n*h):0n,(D*k*k-1n)%h===0n?(D*k*k-1n)/h:0n])if(d>0n&&!marks.has(String(d)))extras.set(String(d),d);
   }
   const small=positiveInputs(co,[...marks],limit);heights+=limit;
   for(const d of extras.values()){cousins++;let yes=true;for(const p of [47n,59n,71n,79n,83n,103n,107n]){let u=(1n+d%p)*(1n+b%p*(d%p))*(1n+c%p*(d%p))%p;if(!u)continue;let z=1n;for(let e=(p-1n)/2n;e;e>>=1n){if(e&1n)z=z*u%p;u=u*u%p;}if(z!==1n){yes=false;break;}}if(yes){const z=F(d);if(sqrt(z)**2n===z)small.push(String(d));}}
   let pool=[...new Set(small)];if(pool.length>=4){const gg=growIntegralMarks(co,pool),hh=inspectHalves(co,gg.marks);pool=[...new Set([...gg.marks,...hh.extra.map(z=>z[0])])].sort((a,b)=>BigInt(a)<BigInt(b)?-1:1);rich.push({r:rr,sign:sign?1:-1,n,abc:co.map(String),marks:pool});}
   hist[pool.length]=(hist[pool.length]||0)+1;
  }
 }return {r0,r1,steps,limit,window,curves,heights,cousins,verifiedControls,hist,rich};
}
const [r0,r1,n,x,w]=process.argv.slice(2).map(Number);console.log(JSON.stringify(scan(r0,r1,n,x,w)));
