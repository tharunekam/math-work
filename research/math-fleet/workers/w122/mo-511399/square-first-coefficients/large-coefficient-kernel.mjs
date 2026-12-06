function sqrt(n){if(n<2n)return n;let s=1n<<BigInt(Math.ceil(n.toString(2).length/2));for(;;){const z=(s+n/s)>>1n;if(z>=s)return s;s=z;}}
function primes(n){let a=new Uint8Array(n+1),p=[];for(let i=2;i<=n;i++)if(!a[i]){p.push(i);for(let j=i*i;j<=n;j+=i)a[j]=1;}return p;}
function factors(n){const out=[];for(let p=2;p*p<=n;p+=p===2?1:2)if(n%p===0){let q=1,e=0;while(n%p===0){q*=p;e++;n/=p;}out.push([p,e,q]);}if(n>1)out.push([n,1,n]);return out;}
function gcd(a,b){while(b){const t=a%b;a=b;b=t;}return a;}
function eg(a,m){let n=m,v=0,s=1;while(a){let q=Math.floor(n/a);[n,a]=[a,n-q*a];[v,s]=[s,v-q*s];}return n===1?(v%m+m)%m:null;}
function power(a,n,p){let r=1;for(;n;n=Math.floor(n/2)){if(n%2)r=r*a%p;a=a*a%p;}return r;}
const mod=(a,p)=>(a%p+p)%p;

function modBig(x,m){const r=x%m;return r<0n?r+m:r;}
function invBig(x,m){let k=m,p=1n,q=0n;while(k){const h=x/k;[x,k]=[k,x-h*k];[p,q]=[q,p-h*q];}if(x!==1n)throw Error("no inverse");return modBig(p,m);}
function rootPrime(n,p){if(p===2)return n%2;if(!n)return 0;if(power(n,(p-1)/2,p)!==1)return null;if(p%4===3)return power(n,(p+1)/4,p);let b=2;while(power(b,(p-1)/2,p)===1)b++;let t=p-1,s=0;while(t%2===0){t/=2;s++;}let x=power(n,(t+1)/2,p),v=power(n,t,p),c=power(b,t,p);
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
function combine(parts){const out=new Map;for(const v of parts)for(const [p,e] of factors(v))out.set(p,(out.get(p)||0)+e);return [...out];}
function directPair(a,b,x,y,Cmax,minimum){
 const dx=combine([1+a*x,1+b*x]).reduce((k,[p,e])=>e%2?k*p:k,1),dy=combine([1+a*y,1+b*y]).reduce((k,[p,e])=>e%2?k*p:k,1);
 const kfs=combine([y,dx,y-x]),K=BigInt(dx)*BigInt(y)*BigInt(y-x),D=combine([x,y,dx,dy]).reduce((k,[p,e])=>e%2?k*BigInt(p):k,1n);
 const Y=BigInt(y),X=BigInt(x),d=BigInt(dx),e=BigInt(dy),hy=Y*d,cap=hy*sqrt((1n+X*Cmax)/d),cap2=cap*cap,hit=new Set;let streams=0;
 function add(H){if(H>cap||H%hy||H<=0n)return;const s=H/hy,T=d*s*s-1n;if(T%X)return;const c=T/X;if(c<=minimum||c>Cmax)return;const F=1n+c*Y;if(F%e)return;const u=sqrt(F/e);if(F!==e*u*u)return;hit.add(String(c));}
 if(D===1n){const ds=[1n];for(const [p,e]of kfs){const len=ds.length;let z=1n;for(let j=1;j<=e;j++){z*=BigInt(p);for(let k=0;k<len;k++)ds.push(ds[k]*z);}}for(const u of ds){const v=K/u;if(u>v||(u+v)%2n)continue;add((u+v)/2n);}}
 else{const ir=sqrt(D);function walk(i,g,fs){if(i<kfs.length){const [p,e]=kfs[i];let gg=g;for(let j=0;j<=Math.floor(e/2);j++){walk(i+1,gg,[...fs,[p,e-2*j]]);gg*=BigInt(p);}return;}const N=K/(g*g);for(const r of rootsGeneral(D,fs)){streams++;let P=-r,Q=N,p0=0n,p1=1n,q0=1n,q1=0n;for(;;){const z=P+ir+(Q<0n?1n:0n);let k=z/Q;if(z%Q!==0n&&(z<0n)!==(Q<0n))k--;const p=k*p1+p0,q=k*q1+q0,V=g*q;if(D*V*V>cap2)break;const H=g*(N*p+r*q);if(H>0n&&H*H-D*V*V===K)add(H);[p0,p1]=[p1,p];[q0,q1]=[q1,q];P=k*Q-P;Q=(D-P*P)/Q;}}}walk(0,1n,[]);}
 return {cs:[...hit],streams};}
function pairBox(a,b,markMax,digits,minC,smallX){const cap=10n**BigInt(digits),minimum=BigInt(minC),models=new Map;let fibers=0,streams=0,incidences=0;
 for(let x=1;x<markMax;x++)for(let y=x+1;y<=markMax;y++){fibers++;const r=directPair(a,b,x,y,cap,minimum);streams+=r.streams;for(const c of r.cs){incidences++;let s=models.get(c);if(!s){s=new Set;models.set(c,s);}s.add(String(x));s.add(String(y));}}
 const h={},seedHist={},rich=[];let scanned=0;for(const [c,ms]of models){const cs=[BigInt(a),BigInt(b),BigInt(c)],rs=(cs[2]-cs[0]-cs[1]),den=cs[0]*cs[1];if(rs>0n&&rs%den===0n)ms.add(String(rs/den));seedHist[ms.size]=(seedHist[ms.size]||0)+1;let marks=[...ms];if(marks.length>=3){scanned++;marks=positiveInputs(cs,marks,smallX);if(marks.length>=4){const g=growIntegralMarks(cs,marks),hh=inspectHalves(cs,g.marks);marks=[...new Set([...g.marks,...hh.extra.map(q=>q[0])])].sort((x,y)=>BigInt(x)<BigInt(y)?-1:1);}}
 h[marks.length]=(h[marks.length]||0)+1;if(marks.length>=4)rich.push({abc:[a,b,c],marks});}
 return {a,b,markMax,digits,minC:String(minC),smallX,fibers,streams,incidences,curves:models.size,seedHist,scanned,h,rich};}
function coefficientControls(){let fibers=0,found=0;for(let a=1;a<=4;a++)for(let b=a+1;b<=7;b++)for(let x=1;x<=8;x++)for(let y=x+1;y<=13;y++){const got=directPair(a,b,x,y,5000n,BigInt(b)).cs.map(Number).sort((u,v)=>u-v),want=[];for(let c=b+1;c<=5000;c++){function ok(t){const F=(1+a*t)*(1+b*t)*(1+c*t),z=Math.round(Math.sqrt(F));return z*z===F;}if(ok(x)&&ok(y))want.push(c);}if(got.join()!==want.join())throw Error("coefficient control "+[a,b,x,y]);fibers++;found+=want.length;}return {fibers,found};}function reconstruct(a,b,markMax,digits,minC,smallX){const cap=10n**BigInt(digits),minimum=BigInt(minC),models=new Map;let fibers=0,streams=0,incidences=0;
 for(let x=1;x<markMax;x++)for(let y=x+1;y<=markMax;y++){fibers++;const r=directPair(a,b,x,y,cap,minimum);streams+=r.streams;for(const c of r.cs){incidences++;let s=models.get(c);if(!s){s=new Set;models.set(c,s);}s.add(String(x));s.add(String(y));}}
 const out=[];for(const [c,ms]of models){const den=BigInt(a*b),n=BigInt(c)-BigInt(a+b);if(n%den===0n&&n>0n)ms.add(String(n/den));out.push({abc:[a,b,c],seed:[...ms]});}return out;}
function exactRoots(D,h){if(h===1)return [0n];let roots=[0n],m=1n;
 for(const [p,e]of factors(h)){const P=BigInt(p),k=2*e;if(D%P===0n)return [];let local;
  if(p===2){local=[1n];let d=2n;for(let j=1;j<k;j++){const r=d*2n,ext=[];for(const x of local)for(const v of [x,x+d])if((v*v-D)%r===0n)ext.push(v);local=ext;d=r;}}
  else{const v=rootPrime(Number(D%P),p);if(v===null)return [];let x=BigInt(v),d=P,inv=invBig(2n*x%P,P);
   for(let j=1;j<k;j++){x+=d*modBig(((D-x*x)/d)*inv,P);d*=P;}local=[x,d-x];}
  const n=P**BigInt(k),iv=invBig(m%n,n),out=[];for(const u of roots)for(const v of local)out.push(u+m*modBig((v-u)*iv,n));roots=out;m*=n;if(!roots.length)break;}
 return roots;}
function projectKernel(a0,b0,d,Xmax){
 const a=BigInt(a0),b=BigInt(b0),h=b-a,den=2n*a*b,off=a+b,Hmax=den*Xmax+off,sqMax=Hmax*Hmax,D0=factors(a0*b0).reduce((u,[p,e])=>e%2?u*BigInt(p):u,1n),ss=gcd(D0,d),D=D0*d/(ss*ss),marks=new Set;
 function add(H){if(H<=off||H>Hmax||(H-off)%den)return;const x=(H-off)/den,P=(1n+a*x)*(1n+b*x);if(P%d===0n&&sqrt(P/d)**2n===P/d)marks.add(x);}
 if(D===1n){for(let u=1n;u<=h;u++)if(h*h%u===0n){const v=h*h/u;if((u+v)%2n===0n)add((u+v)/2n);}return [...marks];}
 const ir=sqrt(D),divs=[1];for(const [p,e] of factors(b0-a0)){const len=divs.length;let t=1;for(let i=1;i<=e;i++){t*=p;for(let j=0;j<len;j++)divs.push(t*divs[j]);}}
 const floor=(x,y)=>{const z=x/y;return x%y!==0n&&(x<0n)!==(y<0n)?z-1n:z;};
 for(const gi of divs){const g=BigInt(gi),h0=(b0-a0)/gi,m=BigInt(h0)**2n;for(const r of exactRoots(D,h0)){let P=-r,Q=m,p0=0n,p1=1n,q0=1n,q1=0n;
  for(;;){const j=floor(P+ir+(Q<0n?1n:0n),Q),p=j*p1+p0,q=j*q1+q0,V=g*q;if(D*V*V>=sqMax)break;const H=g*(m*p+r*q);if(H>off&&H*H-D*V*V===h*h)add(H);[p0,p1]=[p1,p];[q0,q1]=[q1,q];P=j*Q-P;Q=(D-P*P)/Q;}
 }}return [...marks].sort((a,b)=>a<b?-1:1);}
function projectStrong(rows,primeLimit,kernelLimit,digits){
 const pp=primes(primeLimit),H=10n**BigInt(digits),L=BigInt(kernelLimit),cache=new Map,rich=[],hist={};let classes=0,eligible=0,candidates=0,curves=0,maxClasses=0;
 for(const row of rows){const [a0,b0,c0]=row.abc.map((x,i)=>i<2?Number(x):BigInt(x)),c=BigInt(c0),a=BigInt(a0),b=BigInt(b0),ps=pp.filter(p=>(c-a)%BigInt(p)===0n||(c-b)%BigInt(p)===0n),Ds=[1n];for(const p of ps){const n=Ds.length,P=BigInt(p);for(let i=0;i<n;i++)if(Ds[i]*P<=L)Ds.push(Ds[i]*P);}
  const kerSeed=new Set(Ds.map(String));for(const t of row.seed||row.marks||[]){const x=BigInt(t);if(x<10000000n&&(1n+a*x)<1e12&&(1n+b*x)<1e12){let z=1n;const f=new Map;for(const v of [1n+a*x,1n+b*x])for(const [p,e]of factors(Number(v)))f.set(p,(f.get(p)||0)+e);for(const [p,e]of f)if(e%2)z*=BigInt(p);kerSeed.add(String(z));}}
  const dlist=[...kerSeed].map(BigInt),cp=pp.filter(p=>p>2&&c%BigInt(p)===0n),mods=[16,27,25,7,11,13,17,19,23],ok=mods.map(m=>{const squares=Array.from({length:m},(_,i)=>i*i%m);const cc=Number(c%BigInt(m));return Array.from({length:m},(_,d)=>{const s=new Set(squares.map(v=>d*v%m));for(let x=0;x<m;x++)if(s.has((1+cc*x)%m)&&s.has((1+a0*x)*(1+b0*x)%m))return true;return false;});});
  const ms=new Set((row.seed||row.marks||[]).map(String));for(const d of dlist){classes++;if(mods.some((m,i)=>!ok[i][Number(d%BigInt(m))])||cp.some(p=>power(Number(d%BigInt(p)),(p-1)/2,p)!==1))continue;eligible++;
   const key=a0+","+b0+","+d;let xs=cache.get(key);if(!xs){xs=projectKernel(a0,b0,d,H);if(cache.size>8000)cache.clear();cache.set(key,xs);}candidates+=xs.length;
   for(const x of xs){const F=1n+c*x;if(F%d===0n&&sqrt(F/d)**2n===F/d){const Z=F*(1n+a*x)*(1n+b*x);if(sqrt(Z)**2n!==Z)throw Error("false");ms.add(String(x));}}
  }
  hist[ms.size]=(hist[ms.size]||0)+1;curves++;maxClasses=Math.max(maxClasses,dlist.length);if(ms.size>=4)rich.push({abc:row.abc,marks:[...ms].sort((x,y)=>BigInt(x)<BigInt(y)?-1:1)});
 }return {primeLimit,kernelLimit,digits,curves,classes,eligible,candidates,maxClasses,hist,rich};}
function cross(a,b,markMax,digits,minC,primeCap,kernCap,xDigits){const rows=reconstruct(a,b,markMax,digits,BigInt(minC),0),result=projectStrong(rows,primeCap,kernCap,xDigits);return {a,b,markMax,digits,minC:String(minC),...result};}

const [a,b,m,d,min,p,k,n]=process.argv.slice(2);console.log(JSON.stringify(cross(+a,+b,+m,+d,min,+p,k,+n)));
