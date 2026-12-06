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
function family(lo,hi,xBound){const hits=[],models=[];let candidates=0,secants=0,squareProducts=0,threePlus=0;
 const tests=[7,11,13,17,19,23,29].map(p=>{const sq=new Uint8Array(p);for(let i=0;i<p;i++)sq[i*i%p]=1;return [p,sq];});
 const G=(a,b)=>{while(b){const u=a%b;a=b;b=u;}return a<0n?-a:a;};
 const gcdN=(a,b)=>{while(b){const u=a%b;a=b;b=u;}return Math.abs(a);};
 for(let n=lo;n<=hi;n++){const N=n*n,ds=[1];for(const [p,e]of factors(n)){const m=ds.length;let q=1;for(let i=1;i<=2*e;i++){q*=p;for(let j=0;j<m;j++)ds.push(ds[j]*q);}}
  for(const H of ds){if(H<=1)continue;const gg=gcdN(H-1,N);candidates++;
   let pass=true;for(const [p,qr]of tests){const E=gg%p;if(!E)continue;const T=H%p*((N-1)%p)%p,F=(1+T)%p,G=(1+((N/H+1)%p)*T)%p;if(!qr[E*F%p]||!qr[E*G%p]){pass=false;break;}}if(!pass)continue;
   const a=BigInt(N/H),b=BigInt(N-1),d=BigInt(N+1),e=BigInt(gg),X=BigInt(H),Q=BigInt(N),t=X*b;
   const fs=(1n+t)/e,gs=(1n+(a+1n)*t)/e,u=sqrt(fs);if(u*u!==fs)continue;const v=sqrt(gs);if(v*v!==gs)continue;
   squareProducts++;const c=(a+1n)*Q*Q-1n,co=[a,b,c].sort((a,b)=>a<b?-1:1);
   const vals=new Set(['1',String(X),String(Q+X+1n)]);
   for(const z of [-v,v])for(const [p0,q0]of [[d*(z-u),Q],[X*(z+u),Q]]){if(!p0)continue;const g=G(p0,q0),p=p0/g,q=q0/g,S=q*u+p,ell=b*d*q*q-a*e*p*p;
    if(!ell)continue;secants++;const L=ell+2n*a*e*S*p,T=d*L*L-ell*ell,den=a*ell*ell;
    if(T>0n&&T%den===0n){const y=T/den,F=co.reduce((a,b)=>a*(1n+b*y),1n);if(sqrt(F)**2n!==F)throw Error('secant');vals.add(String(y));}
   }
   const ys=positiveInputs(co,[...vals],xBound),gr=growIntegralMarks(co,ys),ha=inspectHalves(co,gr.marks),heights=[...new Set([...gr.marks,...ha.extra.map(r=>r[0])])].sort((a,b)=>BigInt(a)<BigInt(b)?-1:1);
   if(heights.length>=3)threePlus++;const row={n,H,e:gg,abc:co.map(String),secantMarks:[...vals],heights};models.push(row);if(heights.length>=4)hits.push(row);
  }
 }return {lo,hi,xBound,candidates,squareProducts,secants,threePlus,hits,models};}
const [lo,hi,x]=process.argv.slice(2).map(Number);console.log(JSON.stringify(family(lo,hi,x)));
