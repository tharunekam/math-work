function sqrt(n){if(n<2n)return n;let s=1n<<BigInt(Math.ceil(n.toString(2).length/2));for(;;){const z=(s+n/s)>>1n;if(z>=s)return s;s=z;}}
function primes(n){let a=new Uint8Array(n+1),p=[];for(let i=2;i<=n;i++)if(!a[i]){p.push(i);for(let j=i*i;j<=n;j+=i)a[j]=1;}return p;}
function factors(n){const out=[];for(let p=2;p*p<=n;p+=p===2?1:2)if(n%p===0){let q=1,e=0;while(n%p===0){q*=p;e++;n/=p;}out.push([p,e,q]);}if(n>1)out.push([n,1,n]);return out;}
function gcd(a,b){while(b){const t=a%b;a=b;b=t;}return a;}
function eg(a,m){let n=m,v=0,s=1;while(a){let q=Math.floor(n/a);[n,a]=[a,n-q*a];[v,s]=[s,v-q*s];}return n===1?(v%m+m)%m:null;}
function power(a,n,p){let r=1;for(;n;n=Math.floor(n/2)){if(n%2)r=r*a%p;a=a*a%p;}return r;}
const mod=(a,p)=>(a%p+p)%p;

function positiveInputs(abc,[...seed],height){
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
function normUnit(D){const s=sqrt(D);if(s*s===D)return null;let m=0n,d=1n,a=s,p0=0n,p1=1n,q0=1n,q1=0n;for(;;){const p=a*p1+p0,q=a*q1+q0;if(p*p-D*q*q===1n)return [p,q];[p0,p1]=[p1,p];[q0,q1]=[q1,q];m=d*a-m;d=(D-m*m)/d;a=(s+m)/d;}}
function positiveSquare(F){if(F<0n)return false;const t=sqrt(F);return t*t===F;}
function variableOrigin(pCap,turns,nCap,smallBound){
 const results=new Map;let params=0,visits=0,normUnits=0;
 function divisors(n){const a=[1];for(const [p,e]of factors(n)){const len=a.length;let x=1;for(let j=1;j<=e;j++){x*=p;for(let i=0;i<len;i++)a.push(a[i]*x);}}return a;}
 function roots(h){let z=[0],d=1;for(const [p,e,j]of factors(h)){const local=j===2?[1]:p===2&&e>=3?[1,j-1,j/2-1,j/2+1]:[1,j-1],u=eg(d%j,j),ar=[];for(const r of z)for(const b of local)ar.push(r+d*(mod((b-r)*u,j)));z=ar;d*=j;}return z;}
 for(let P=1;P<=pCap;P++){const p=BigInt(P),sq=P*P,Ms=divisors(sq).filter(z=>2*z%P===0);for(const r of roots(sq))for(let h=0;h<=turns;h++){const m=r+h*sq;if(m<2)continue;const t=(m*m-1)/sq;if(!Number.isSafeInteger(t))throw Error("range");const T=BigInt(t);
  for(let Q=1;Q<=P;Q++){if(gcd(Q,P)!==1)continue;const q=BigInt(Q),num=t*Q*Q-1;for(const m0 of Ms){if(num%m0)continue;const M=BigInt(m0),a=BigInt(num/m0),b=BigInt(t*sq/m0);if(a<=0n||a>=b)continue;params++;const u=2n*a*M+1n,v=2n*M*q/p;if(u*u-a*b*v*v!==1n)throw Error("unit");normUnits++;
   for(const sg of [-1n,1n]){let A=1n,U=sg;for(let n=0;n<nCap;n++){const Ap=u*A+a*v*U,Up=u*U+b*v*A,S=q*U+p*A,cp=T*S*S-1n;
    if(S!==q*Up-p*Ap||A*A<1n||(A*A-1n)%a||Up*Up!==1n+b*((Ap*Ap-1n)/a))throw Error("neighbor");const old=(A*A-1n)/a,next=(Ap*Ap-1n)/a;A=Ap;U=Up;if(old<=0n||next<=0n||old===next||cp%M)continue;const c=cp/M;if(c<=b)continue;visits++;
    const G=gcd(gcd(a,b),c),den=a*b,rn=G*(c-a-b);if(rn<=0n||rn%den)continue;const xyz=[a/G,b/G,c/G],seed=[M*G,old*G,next*G,rn/den].map(String);if(new Set(seed).size!==4)continue;
    const key=xyz.join(',');if(!results.has(key))results.set(key,{presentation:[P,Q,m,m0,n,Number(sg)],abc:xyz.map(String),seed});}
   }
  }}
 }}
 let hist={},rich=[],extras=0;
 for(const row of results.values()){const abc=row.abc.map(BigInt),ms=positiveInputs(abc,row.seed,smallBound),g=growIntegralMarks(abc,ms),h=inspectHalves(abc,g.marks),marks=[...new Set([...g.marks,...h.extra.map(z=>z[0])])].sort((x,y)=>BigInt(x)<BigInt(y)?-1:1);
  hist[marks.length]=(hist[marks.length]||0)+1;if(marks.length>4){extras++;rich.push({...row,marks});}}
 return {pCap,turns,nCap,smallBound,params,visits,normUnits,curves:results.size,hist,rich,rows:[...results.values()]};}

const v=process.argv.slice(2).map(Number);if(v.length!==4)throw Error("expected pMax mTurns nMax xMax");console.log(JSON.stringify(variableOrigin(...v)));
