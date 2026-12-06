import {readFileSync} from 'node:fs';
function sqrt(n){if(n<2n)return n;let s=1n<<BigInt(Math.ceil(n.toString(2).length/2));for(;;){const z=(s+n/s)>>1n;if(z>=s)return s;s=z;}}
function primes(n){let a=new Uint8Array(n+1),p=[];for(let i=2;i<=n;i++)if(!a[i]){p.push(i);for(let j=i*i;j<=n;j+=i)a[j]=1;}return p;}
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
function fourSource(t){
 const B=t*t+2n,c=B**4n-4n*B**3n+5n*B*B-3n*B+1n,R=B**3n-4n*B*B+5n*B-4n;
 const xcommon=B-1n,marks=[xcommon],values=[B*(B*B-B+1n)*(B-2n)],F=x=>(1n+x)*(1n+B*x)*(1n+c*x);
 for(const e of [-1n,1n]){const s=t*t+e*t+1n,x=s*s-1n,h=t**3n+e*t*t+2n*t+e,k=t**6n+e*t**5n+3n*t**4n+2n*e*t**3n+2n*t*t+e*t-1n;
  if(1n+B*x!==h*h||1n+c*x!==k*k)throw Error('factor identity');marks.push(x);values.push(s*h*k);}
 marks.push(R);values.push((1n+R)*(1n+B*R));for(let i=0;i<4;i++)if(marks[i]<=0n||(i&&marks[i]<=marks[i-1])||F(marks[i])!==values[i]*values[i])throw Error('four input');return {abc:[1n,B,c],marks};}
function finiteFour(top,cap,catalog){const seeds=[...new Set(catalog.flatMap(r=>r.marks))].map(BigInt),filters=primes(113).filter(p=>p>=7).map(p=>{const ok=new Uint8Array(p);for(let j=0;j<p;j++)ok[j*j%p]=1;return {p,P:BigInt(p),ok};});
 const tally={top,cap,curves:0,smallPairs:0,structured:0,exact:0,chords:0,divisible:0,halves:0,translations:0},extra=[];
 for(let tt=2;tt<=top;tt++){const t=BigInt(tt),{abc,marks}=fourSource(t),[a,b,c]=abc,F=x=>(1n+x)*(1n+b*x)*(1n+c*x),out=new Set(positiveInputs(abc,marks.map(String),cap)),pool=new Set(seeds.map(String));
  for(let d=-40n;d<=40n;d++){const y=t*t+1n+d*t,z=t**3n+d*t*t+2n*t+d,l=t**3n+d*t+1n;for(const s of [y,z,l])if(s>1n){const q=s*s-1n;pool.add(String(q));if(q%b===0n)pool.add(String(q/b));if(q%c===0n)pool.add(String(q/c));}}
  const mods=filters.map(({p,P,ok})=>{const A=Number(b%P),B=Number(c%P);return {P,ok:Array.from({length:p},(_,j)=>ok[(1+j)*(1+A*j)%p*(1+B*j)%p])};});
  for(const ax of pool){const x=BigInt(ax);if(x<=BigInt(cap)||out.has(ax))continue;tally.structured++;if(mods.some(z=>!z.ok[Number(x%z.P)]))continue;tally.exact++;if(sqrt(F(x))**2n===F(x))out.add(ax);}
  const g=growIntegralMarks(abc,[...out],5),h=inspectHalves(abc,g.marks);for(const x of g.marks)out.add(x);for(const [x]of h.extra)out.add(x);tally.curves++;tally.smallPairs+=cap;tally.chords+=h.chords;tally.divisible+=h.divisible;tally.halves+=h.halfCoordinates;tally.translations+=h.translatedCoordinates;
  if(out.size>4)extra.push({t:tt,abc:abc.map(String),marks:[...out].sort((a,b)=>BigInt(a)<BigInt(b)?-1:1)});
 }return {tally,extra};}
const catalogue=JSON.parse(readFileSync(new URL('../pell-secant-orbits/source-models.json',import.meta.url),'utf8'));
console.log(JSON.stringify(finiteFour(4096,262144,catalogue)));
