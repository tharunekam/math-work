import {readFileSync} from 'node:fs';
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
function pooledInputs(row,radius,maxDigits,smallBound,otherHeights){
 const abc=row.abc.map(BigInt),src=(row.marks||row.seed).map(BigInt),squ=n=>{const r=sqrt(n);return r*r===n;},linked=src.filter(x=>abc.every(a=>squ(1n+a*x)));if(linked.length<2)return null;
 const [x,y]=linked,xy=x*y,tv=new Set([1n,2n,3n,4n]);for(const z of src)if(z!==x&&z!==y){for(const v of [z,2n*z,abc[0]*z,2n*abc[0]*z]){tv.add(v);if(v%2n===0n)tv.add(v/2n);}}
 let B=null,A=null;for(const t of [...tv].sort((a,b)=>a<b?-1:1)){const z=1n+t*t*xy,u=sqrt(z);if(u*u===z){A=u;B=t;break;}}if(B===null)return null;const limit=10n**BigInt(maxDigits),pool=new Set;
 for(const c of [0n,...abc]){const U=sqrt(1n+c*x),V=sqrt(1n+c*y);if(c>0n)pool.add(c);for(const sign of [-1n,1n]){let u=U,v=sign*V;for(let k=1;k<=radius;k++){[u,v]=[A*u+x*B*v,y*B*u+A*v];const z=(u*u-1n)/x;if(z<0n||1n+z*x!==u*u||1n+z*y!==v*v)throw Error("unit");if(z>limit&&k>1)break;if(z>0n&&z<=limit)pool.add(z);}}}
 const cs=[...pool].sort((a,b)=>a<b?-1:1);const pp=primes(1900).filter(p=>p>1300),pp32=pp.slice(0,36),masks=pp32.map(p=>{const z=new Uint8Array(p);for(let k=0;k<p;k++)z[k*k%p]=1;return z;}),rem=pp32.map(p=>cs.map(c=>Number(c%BigInt(p)))),poolN=cs.length,hits=new Map;
 function observe(i,j,k,z){let code=(i*poolN+j)*poolN+k,ar=hits.get(code);if(!ar){ar=[];hits.set(code,ar);}ar.push(z);}
 let scanned=0,exact=0;const scan=(z)=>{if(z===x||z===y||z<1n)return;scanned++;const signs=new Uint32Array(poolN);let good=0;for(let l=0;l<pp32.length;l++){const p=pp32[l],t=Number(z%BigInt(p));if(!t)continue;let ok=true;const vs=new Uint16Array(poolN);for(let i=0;i<poolN;i++){vs[i]=(1+t*rem[l][i])%p;if(!vs[i]){ok=false;break;}}if(!ok)continue;
  for(let i=0;i<poolN;i++)if(!masks[l][vs[i]])signs[i]|=1<<good;if(++good>=21)break;}
  const tab=new Map;for(let i=0;i<poolN;i++){let t=tab.get(signs[i]);if(t)t.push(i);else tab.set(signs[i],[i]);}let fac=null;
  for(let i=0;i<poolN;i++)for(let j=i+1;j<poolN;j++){const ks=tab.get(signs[i]^signs[j]);if(!ks)continue;for(const k of ks){if(k<=j)continue;exact++;if(!fac)fac=cs.map(c=>1n+c*z);if(squ(fac[i]*fac[j]*fac[k]))observe(i,j,k,z);}}
 };
 for(let t=1;t<=smallBound;t++)scan(BigInt(t));const zz=new Set([...otherHeights.map(BigInt),...src,...cs]);for(const t of zz)if(t>BigInt(smallBound))scan(t);
 let triplesHit=0,four=0;const rich=[],newModels=new Set;
 for(const [code,marks]of hits){triplesHit++;const k=code%poolN,j=Math.floor(code/poolN)%poolN,i=Math.floor(code/(poolN*poolN)),raw=[cs[i],cs[j],cs[k]],g=gcd(gcd(raw[0],raw[1]),raw[2]),a=raw.map(t=>t/g),key=a.join(',');if(key===abc.join(',')||newModels.has(key))continue;newModels.add(key);
  const ms=new Set([x,y,...marks].map(z=>String(z*g)));const rn=a[2]-a[1]-a[0],d=a[1]*a[0];if(rn>0n&&rn%d===0n)ms.add(String(rn/d));if(ms.size<4)continue;four++;const gg=growIntegralMarks(a,ms),hh=inspectHalves(a,gg.marks),out=[...new Set([...gg.marks,...hh.extra.map(w=>w[0])])].sort((s,t)=>BigInt(s)<BigInt(t)?-1:1);if(out.length>=5||rich.length<4)rich.push({abc:a.map(String),marks:out});}
 return {original:abc.map(String),x:String(x),y:String(y),radius,maxDigits,smallBound,poolN,scanned,exact,triplesHit,four,rich};}

const [source,r,d,h]=process.argv.slice(2),rows=JSON.parse(readFileSync(source,"utf8")),heights=[...new Set(rows.flatMap(z=>z.marks))];console.log(JSON.stringify(rows.map(z=>pooledInputs(z,+r,+d,+h,heights)).filter(Boolean)));
