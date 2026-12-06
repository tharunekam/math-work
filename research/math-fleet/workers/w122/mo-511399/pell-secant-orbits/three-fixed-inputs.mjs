import {readFileSync} from 'node:fs';
function sqrt(n){if(n<2n)return n;let s=1n<<BigInt(Math.ceil(n.toString(2).length/2));for(;;){const z=(s+n/s)>>1n;if(z>=s)return s;s=z;}}
function primes(n){let a=new Uint8Array(n+1),p=[];for(let i=2;i<=n;i++)if(!a[i]){p.push(i);for(let j=i*i;j<=n;j+=i)a[j]=1;}return p;}
const fp=primes(1000000),fc=new Map;function factors(n){if(fc.has(n))return fc.get(n);const key=n,out=[];for(const p of fp){if(p*p>n)break;if(n%p)continue;let q=1,e=0;while(n%p===0){q*=p;e++;n/=p;}out.push([p,e,q]);}if(n>1)out.push([n,1,n]);if(fc.size>60000)fc.clear();fc.set(key,out);return out;}
function gcd(a,b){while(b){const t=a%b;a=b;b=t;}return a;}
function eg(a,m){let n=m,v=0,s=1;while(a){let q=Math.floor(n/a);[n,a]=[a,n-q*a];[v,s]=[s,v-q*s];}return n===1?(v%m+m)%m:null;}
function power(a,n,p){let r=1;for(;n;n=Math.floor(n/2)){if(n%2)r=r*a%p;a=a*a%p;}return r;}
const mod=(a,p)=>(a%p+p)%p;

function modBig(x,m){const r=x%m;return r<0n?r+m:r;}
function invBig(x,m){let k=m,p=1n,q=0n;while(k){const h=x/k;[x,k]=[k,x-h*k];[p,q]=[q,p-h*q];}if(x!==1n)throw Error("no inverse");return modBig(p,m);}
function rootLarge(num,prime){const p=BigInt(prime),n=BigInt(num);function pw(x,a){let z=1n;while(a){if(a&1n)z=z*x%p;x=x*x%p;a>>=1n;}return z;}if(!n)return 0;if(pw(n,(p-1n)/2n)!==1n)return null;if(p%4n===3n)return Number(pw(n,(p+1n)/4n));let z=2n;while(pw(z,(p-1n)/2n)===1n)z++;let s=0n,q=p-1n;while(!(q&1n)){q>>=1n;s++;}let x=pw(n,(q+1n)/2n),t=pw(n,q),c=pw(z,q);while(t!==1n){let i=0n,w=t;while(w!==1n){w=w*w%p;i++;}const b=pw(c,1n<<(s-i-1n));x=x*b%p;c=b*b%p;t=t*c%p;s=i;}return Number(x);}
function rootPrime(n,p){if(p>40000000)return rootLarge(n,p);if(p===2)return n%2;if(!n)return 0;if(power(n,(p-1)/2,p)!==1)return null;if(p%4===3)return power(n,(p+1)/4,p);let b=2;while(power(b,(p-1)/2,p)===1)b++;let t=p-1,s=0;while(t%2===0){t/=2;s++;}let x=power(n,(t+1)/2,p),v=power(n,t,p),c=power(b,t,p);
 while(v!==1){let z=v,i=0;while(z!==1){z=z*z%p;i++;}if(i>=s)throw Error("prime square");const w=power(c,2**(s-i-1),p);x=x*w%p;c=w*w%p;v=v*c%p;s=i;}return x;}
function rootsGeneral(D,fs){let m=1n,roots=[0n];for(const [p,k]of fs){if(!k)continue;const P=BigInt(p),abs=P**BigInt(k);let local;
 if(D%P===0n){if(k>1)return [];local=[0n];}
 else if(p===2){local=[1n];let n=2n;for(let j=1;j<k;j++){const m2=2n*n,ar=[];for(const t of local)for(const a of [t,t+n])if((a*a-D)%m2===0n)ar.push(a);local=ar;n=m2;}}
 else{const v=rootPrime(Number(D%P),p);if(v===null)return [];let r=BigInt(v),n=P,iv=invBig(2n*r%P,P);for(let j=1;j<k;j++){r+=n*modBig((D-r*r)/n*iv,P);n*=P;}local=[r,n-r];}
 const inv=invBig(m%abs,abs),ar=[];for(const r of roots)for(const t of local)ar.push(r+m*modBig((t-r)*inv,abs));m*=abs;roots=ar;if(!roots.length)break;
 }return roots;}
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
function wordPool(co,marks,L){
 const [a,b,c]=co,N=a*b*c,A=a*b+a*c+b*c,B=(a+b+c)*N,rr=[-a*b,-a*c,-b*c],cc=rr.map((r,i)=>(r-rr[(i+1)%3])*(r-rr[(i+2)%3])), F=x=>(1n+a*x)*(1n+b*x)*(1n+c*x),seed=new Set(marks.map(String)),out=new Set(seed);let words=0,positions=0;
 const gs=[0n,2n,3n].map(x=>{const d=F(x),y=sqrt(d);if(y*y!==d)throw Error('bad point');return [N*x,N*y];});
 function normal(u,v,w){if(!w)return null;const gg=gcd(u<0n?-u:u,w*w),d=sqrt(gg);if(d*d!==gg||v%(d*gg))throw Error('homogeneous reduction');u/=gg;v/=d*gg;w/=d;if(w<0n){w=-w;v=-v;}return [u,v,w];}
 function add(P,G,s){let [x,y]=G;y*=s;if(!P)return [x,y,1n];const [u,v,w]=P,w2=w*w,w3=w2*w,dx=u-x*w2,dy=v-y*w3;
  if(!dx){if(dy)return null;const t=2n*y,h=3n*x*x+2n*A*x+B,z=h*h-(A+2n*x)*t*t;return normal(z,h*(x*t*t-z)-y*t*t*t,t);}
  const t=w*dx,z=dy*dy-((A+x)*w2+u)*dx*dx;return normal(z,dy*(x*t*t-z)-y*t*t*t,t);}
 function test(u,v){if(v<0n){u=-u;v=-v;}if(v<=0n||u<N*v||u%(N*v))return;const z=u/(N*v),key=String(z);if(!out.has(key)){if(sqrt(F(z))**2n!==F(z))throw Error('false word');out.add(key);}}
 function record(P){words++;if(!P)return;const [u,v,w]=P,t=w*w;positions+=4;test(u,t);for(let j=0;j<3;j++){const den=u-rr[j]*t;if(den)test(rr[j]*den+cc[j]*t,den);}}
 function walk(i,P,rem,first){if(i===3){record(P);return;}walk(i+1,P,rem,first);for(const sig of first?[1n]:[-1n,1n]){let Q=P;for(let n=1;n<=rem;n++){Q=add(Q,gs[i],sig);walk(i+1,Q,rem-n,false);}}}
 walk(0,null,L,true);return {L,words,positions,extra:[...out].filter(v=>!seed.has(v))};}

function fourFamily(maxIndex,smallCap,catalog){const cat=[...new Set(catalog.flatMap(r=>r.marks.map(String)))].map(BigInt),mods=primes(139).filter(p=>p>=5).map(p=>{const sq=new Uint8Array(p);for(let j=0;j<p;j++)sq[j*j%p]=1;return {p,P:BigInt(p),sq};});
 const stat={maxIndex,smallCap,curves:0,smallTested:0,structured:0,exactStructured:0,words:0,wordCoordinates:0,hist:{},extra:[],wordRows:[],first:[]};
 for(const [Z0,W0]of [[7n,1n],[11n,2n]]){let z=Z0,w=W0;
  for(let j=0;j<=maxIndex;j++){if(z*z-24n*w*w!==25n)throw Error('norm');if(z>11n&&(z-11n)%36n===0n){const n=(z-11n)/36n,b=3n*n+1n,c=24n*n*n+12n*n+1n,Y=288n*n*n+192n*n+26n,co=[n,b,c],F=x=>(1n+n*x)*(1n+b*x)*(1n+c*x),seed=[2n,3n,8n,Y];
    const S=sqrt(6n*n+1n),T=sqrt(9n*n+4n);if(S*S!==6n*n+1n||T*T!==9n*n+4n||S*T!==w)throw Error('individual squares');
    const roots=[3n*(2n*n+1n)*(4n*n+1n),(6n*n+2n)*w,(8n*n+1n)*(8n*b+1n),3n*(2n*n+1n)*(12n*n+1n)*(12n*n+3n)*(48n*n*n+28n*n+3n)];for(let i=0;i<4;i++)if(F(seed[i])!==roots[i]**2n)throw Error('direct section');
    const marks=new Set(positiveInputs(co,seed.map(String),smallCap));stat.smallTested+=smallCap;stat.curves++;
    if(j<=12)stat.first.push({Z0:String(Z0),j,n:String(n),fourth:String(Y)});
    let ms=new Set(cat.map(String));for(let a=-5n;a<=5n;a++)for(let e=-5n;e<=5n;e++)for(let h=-4n;h<=4n;h++){let v=a*n+e*w+h;if(v<0n)v=-v;if(v>0n)ms.add(String(v));if(v>1n){const q=v*v-1n;for(const k of co)if(q%k===0n)ms.add(String(q/k));}
       const r=a*S+e*T+h;if(r>1n){const q=r*r-1n;ms.add(String(q));for(const k of co)if(q%k===0n)ms.add(String(q/k));}}
    const sets=mods.map(({p,P,sq})=>{const [a,b,c]=co.map(v=>Number(v%P));return {P,ok:Uint8Array.from({length:p},(_,i)=>sq[((1+a*i)*(1+b*i)%p)*(1+c*i)%p])};});
    for(const key of ms){const x=BigInt(key);if(x<=BigInt(smallCap)||marks.has(key))continue;stat.structured++;if(sets.some(({P,ok})=>!ok[Number(x%P)]))continue;stat.exactStructured++;const val=F(x);if(sqrt(val)**2n===val)marks.add(key);}
    const L=j<=5?14:j<=11?9:j<=23?6:j<=53?4:j<=110?3:0;if(L){const ww=wordPool(co,[...marks],L);for(const t of ww.extra)marks.add(t);stat.words+=ww.words;stat.wordCoordinates+=ww.positions;stat.wordRows.push({Z0:String(Z0),j,L,words:ww.words,positions:ww.positions,extra:ww.extra});}
    stat.hist[marks.size]=(stat.hist[marks.size]||0)+1;if(marks.size>4)stat.extra.push({Z0:String(Z0),j,abc:co.map(String),marks:[...marks]});
   }
   [z,w]=[5n*z+24n*w,z+5n*w];
  }
 }return stat;}
const [n,x]=process.argv.slice(2).map(Number);console.log(JSON.stringify(fourFamily(n,x,JSON.parse(readFileSync(new URL('./source-models.json',import.meta.url),'utf8')))));