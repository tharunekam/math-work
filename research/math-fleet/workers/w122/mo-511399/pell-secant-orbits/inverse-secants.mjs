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
function translatePool(cs,pool,nMax){
 const [a,b,c]=cs,A=a*b+a*c+b*c,N=a*b*c,B=(a+b+c)*N,F=x=>(1n+a*x)*(1n+b*x)*(1n+c*x),roots=[-a*b,-a*c,-b*c],abc=[];for(let i=0;i<3;i++)abc.push((roots[i]-roots[(i+1)%3])*(roots[i]-roots[(i+2)%3]));
 const out=new Set(pool),points=[...new Set(['0',...pool])].map(v=>{const x=BigInt(v),y=sqrt(F(x));if(y*y!==F(x))throw Error('seed ordinate');return [N*x,N*y];});
 function take(u,v){if(v<0n){u=-u;v=-v;}if(v<=0n||u<N*v)return;const t=N*v;if(u%t)return;const x=u/t;if(!out.has(String(x))){const t=F(x);if(sqrt(t)**2n!==t)throw Error('translate positive check');out.add(String(x));}}
 function admit(u,v){take(u,v);for(let i=0;i<3;i++){const r=roots[i],h=u-r*v;if(h)take(r*h+abc[i]*v,h);}}
 function twice(x,y){if(!y)return;const m=3n*x*x+2n*A*x+B,h=4n*y*y;admit(m*m-(A+2n*x)*h,h);}
 const aa=(a+b+c),U2=aa*aa-4n*A,T2=[U2,-8n*N-aa*U2,2n];let T=[0n,N,1n];
 for(const [x,y]of points){admit(x,1n);twice(x,y);}
 for(let n=1;n<=nMax;n++){if(T){let [u,v,w]=T;const w2=w*w,w3=w2*w;for(const [x,y]of points){const d=x*w2-u;if(!d){if(y*w3===v||y*w3===-v)twice(x,y);continue;}const d2=d*d,h=w2*d2,s=(A+x)*h+u*d2;for(const sign of [-1n,1n]){const rise=y*w3+sign*v;admit(rise*rise-s,h);}}
   if(n>=nMax)break;if(!u){T=v===-N*w3?null:T2;continue;}const h=v-N*w3,q=w*u,nu=h*h-(A*w2+u)*u*u,nv=-N*q*q*q-h*nu,gg=gcd(nu<0n?-nu:nu,q*q),rr=sqrt(gg);if(rr*rr!==gg)throw Error('coordinate square denominator');T=[nu/gg,nv/(rr*gg),q/rr];}
  else T=[0n,N,1n];}
 out.delete('0');return [...out].sort((a,b)=>BigInt(a)<BigInt(b)?-1:1);
}
function inverse(a,b,x,mode='auto'){
 const A=BigInt(a),B0=BigInt(b),X=BigInt(x),d=1n+A*X,e=1n+B0*X,B=d*e,ab=A*B0,p0=ab*X*X,C=p0*B,r=B-d,s1=B-e,g=gcd(B,ab),map=new Map,kk=new Map;
 function acc(m,n,mult){for(const [p,v]of factors(n))m.set(p,(m.get(p)||0)+mult*v);}
 acc(map,1+a*x,1);acc(map,1+b*x,1);let b0=1n,S=1n;for(const [p,v]of map){if(v%2)b0*=BigInt(p);S*=BigInt(p)**BigInt(v>>1);}
 for(const [v,k]of [[4,1],[a,1],[b,1],[b-a,2],[x,5],[Number(g),1]])acc(kk,v,k);
 const fs=[...kk],size=fs.reduce((u,v)=>u*(v[1]+1),1),limit=(4n*X+3n)*S,out=new Map;let tested=0,roots=0;
 function hit(w,q){const z=b0*w*w-1n;if(z%X)return;const c=z/X;if(c<=B0||!q)return;const h=b0*S*w,m=h-B,D=B*q,v=D*D,n=4n*X*B*m*(m+r)*(m+s1);if(!n||n%v)return;const y=X+n/v;if(y<=0n)return;
  const f=(1n+A*y)*(1n+B0*y)*(1n+c*y);if(sqrt(f)**2n!==f)throw Error('wrong recovered secant');const key=[String(c),String(y)].join(',');out.set(key,[String(c),String(y)]);}
 function divisor(z){for(const q of [z,-z]){tested++;const t=q+p0;if(t<0n||t%b0)continue;const n=t/b0;const n16=Number(n%16n);if(n16!==0&&n16!==1&&n16!==4&&n16!==9)continue;const j=sqrt(n);if(j*j!==n)continue;roots++;hit(S+j,q);if(j)hit(S-j,q);}}
 const route=mode==='auto'?(limit<=2n*BigInt(size)?'height':'divisor'):mode;
 if(route==='height'){for(let v=1n;v<=limit;v++){tested++;if((b0*v*v-1n)%X)continue;roots++;for(const w of [-v,v]){const t=w-S;hit(w,b0*t*t-p0);}}}
 else{function walk(i,v){if(i===fs.length){divisor(v);return;}const [p,e]=fs[i];for(let j=0;j<=e;j++){walk(i+1,v);v*=BigInt(p);}}walk(0,1n);}
 return {route,tested,roots,hit:[...out.values()].sort((a,b)=>BigInt(a[0])<BigInt(b[0])?-1:BigInt(a[0])>BigInt(b[0])?1:BigInt(a[1])<BigInt(b[1])?-1:1)};}
function complete(cases,smallBound){const maps=new Map, totals={cases:cases.length,height:0,divisor:0,tested:0,roots:0,links:0,models:0,hist:{},rich:[]};for(const row of cases){const [a,b,x]=row;const r=inverse(a,b,x);totals[r.route]++;totals.tested+=r.tested;totals.roots+=r.roots;totals.links+=r.hit.length;
 for(const [c,y]of r.hit){const id=[a,b,c].join(',');let m=maps.get(id);if(!m){m={co:[BigInt(a),BigInt(b),BigInt(c)],marks:new Set,links:[]};maps.set(id,m);}m.marks.add(String(x));m.marks.add(y);m.links.push([x,y]);}}
 for(const row of maps.values()){totals.models++;const {co,marks,links}=row,rr=co[2]-co[0]-co[1],ab=co[0]*co[1];if(rr>0n&&rr%ab===0n)marks.add(String(rr/ab));let ys=translatePool(co,[...marks],6);ys=positiveInputs(co,ys,ys.length>=3?smallBound:8192);if(ys.length>=4){const g=growIntegralMarks(co,translatePool(co,ys,10)),h=inspectHalves(co,g.marks);ys=[...new Set([...g.marks,...h.extra.map(z=>z[0])])].sort((p,q)=>BigInt(p)<BigInt(q)?-1:1);totals.rich.push({abc:co.map(String),marks:ys,links});}totals.hist[ys.length]=(totals.hist[ys.length]||0)+1;}
 return totals;}
function controls(){let cases=0,links=0;for(let a=1;a<=6;a++)for(let b=a+1;b<=13;b++)for(let x=1;x<=15;x++){const l=inverse(a,b,x,'height'),r=inverse(a,b,x,'divisor');if(JSON.stringify(l.hit)!==JSON.stringify(r.hit))throw Error('different methods');cases++;links+=l.hit.length;}return {cases,links};}

if(process.argv[2]==='controls')console.log(JSON.stringify(controls()));
else if(process.argv[2]==='catalog'){const rows=JSON.parse(readFileSync(new URL('./source-models.json',import.meta.url),'utf8')),cases=new Map;
 for(const row of rows){const [a,b]=row.abc.map(Number);for(const mark of row.marks){const x=Number(mark);if(x<1||x>1e9||a*b>1e12||1+b*x>1e12)continue;cases.set([a,b,x].join(','),[a,b,x]);}}
 console.log(JSON.stringify(complete([...cases.values()],131072)));}
else{const [a,b,x]=process.argv.slice(2).map(Number);console.log(JSON.stringify(inverse(a,b,x)));}
