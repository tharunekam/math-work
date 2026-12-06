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
function orbitPairs(A0,B0,seedBound,indexCap,maxDigits,smallBound){
 const a=BigInt(A0),b=BigInt(B0),unit=normUnit(a*b),H=10n**BigInt(maxDigits),pool=new Map;
 function note(A,U){if(A<0n)A=-A;if(U<0n)U=-U;if(A*A<1n||(A*A-1n)%a)return;const x=(A*A-1n)/a;if(x>H||U*U!==1n+b*x)return;pool.set(String(x),[x,A,U]);}
 for(let x=0;x<=seedBound;x++){const z=BigInt(x),A=sqrt(1n+a*z),U=sqrt(1n+b*z);if(A*A!==1n+a*z||U*U!==1n+b*z)continue;note(A,U);if(!unit)continue;for(const sign of [-1n,1n]){let y=A,z=sign*U;for(let i=0;i<indexCap;i++){[y,z]=[unit[0]*y+a*unit[1]*z,unit[0]*z+b*unit[1]*y];if(y*y>1n+a*H&&i>0)break;note(y,z);}}}
 const points=[...pool.values()].filter(t=>t[0]>0n).sort((u,v)=>u[0]<v[0]?-1:1),models=new Map;let tested=0;
 function ratioMarks(row,cs,n,d){if(!d||n%d||n/d<=0n)return;const x=n/d;if(positiveSquare((1n+a*x)*(1n+b*x)*(1n+cs*x)))row.add(String(x));}
 for(let i=0;i<points.length;i++){const [x,A,U]=points[i];for(let j=i+1;j<points.length;j++){const [y,E,V]=points[j];for(const uSign of [-1n,1n])for(const aSign of [-1n,1n]){
   const p=uSign*V-U,q=A+aSign*E;if(!p||!q)continue;const ell=b*q*q-a*p*p;
   for(let form=1;form<=2;form++){tested++;const t=form===1?b*q:a*p,d=form===1?p:q,dd=d*d,cn=(a+b+a*b*x)*dd+2n*t*d*A*U+t*t*x;if(cn%dd)continue;const c=cn/dd;if(c<=b)continue;
    if(!positiveSquare(1n+c*x)||!positiveSquare(1n+c*y))throw Error("pair square");
    const key=String(c);let row=models.get(key);if(!row){row=new Set;models.set(key,row);}row.add(String(x));row.add(String(y));ratioMarks(row,c,c-a-b,a*b);
    if(form===1){ratioMarks(row,c,p*p,ell);ratioMarks(row,c,a*p*p,b*ell);}else{ratioMarks(row,c,-q*q,ell);ratioMarks(row,c,-b*q*q,a*ell);}
   }
 }}}
 const h={},rawH={},rich=[];let scanned=0,poolAdded=0,smallAdded=0,groupAdded=0;
 for(const [cs,marks]of models){const c=BigInt(cs),abc=[a,b,c];for(const [x]of points)if(!marks.has(String(x))&&positiveSquare(1n+c*x)){marks.add(String(x));poolAdded++;}
  const count=marks.size;rawH[count]=(rawH[count]||0)+1;if(count>=3){scanned++;const ms=positiveInputs(abc,[...marks],smallBound);smallAdded+=ms.length-count;for(const x of ms)marks.add(x);
  if(marks.size>=4){const grp=growIntegralMarks(abc,marks);for(const x of grp.marks)if(!marks.has(x)){marks.add(x);groupAdded++;}const half=inspectHalves(abc,grp.marks);for(const [x]of half.extra)if(!marks.has(x)){marks.add(x);groupAdded++;}}}
  h[marks.size]=(h[marks.size]||0)+1;if(marks.size>=4)rich.push([cs,[...marks].sort((u,v)=>BigInt(u)<BigInt(v)?-1:1)]);}
 return {a:A0,b:B0,seedBound,indexCap,maxDigits,smallBound,points:points.length,tested,curves:models.size,scanned,poolAdded,smallAdded,groupAdded,rawH,h,rich};}

const v=process.argv.slice(2).map(Number);if(v.length!==6)throw Error("expected a,b,seedBound,indexCap,maxDigits,smallBound");console.log(JSON.stringify(orbitPairs(...v)));
