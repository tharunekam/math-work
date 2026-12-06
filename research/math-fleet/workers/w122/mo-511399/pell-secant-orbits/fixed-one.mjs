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
function squareHeightMarks(a,b,c,k,yMax){
 const K=Number(k),others=k===a?[b,c]:[a,c],offsets=[];for(let r=0;r<K;r++)if((r*r-1)%K===0)offsets.push(r);
 const filt=[];for(const p of primes(181).filter(p=>p>=5&&K%p!==0)){const m=K%p,U=Number(others[0]%BigInt(p)),V=Number(others[1]%BigInt(p)),sq=new Uint8Array(p);for(let j=0;j<p;j++)sq[j*j%p]=1;
  const good=new Uint8Array(p);let sum=0;for(let y=0;y<p;y++){const z=y*y%p,s=mod(m+U*(z-1),p)*mod(m+V*(z-1),p)%p;good[y]=sq[s];sum+=good[y];}if(sum===p)continue;
  const words=new Uint32Array(p);let w=0;for(let j=0;j<32;j++)w|=good[j*m%p]<<j;
  for(let j=0;j<p;j++){const y=j*m%p;words[y]=w;w=(w>>>1)|(good[(y+32*m)%p]<<31);}filt.push({p,m,sum,words});}
 filt.sort((s,t)=>s.sum*t.p-t.sum*s.p);const hits=new Set;let tested=0,positions=0;
 for(const r of offsets){const last=Math.floor((yMax-r)/K);if(last<0)continue;positions+=last+1;const size=1+Math.floor(last/32),live=Uint32Array.from({length:size},(_,i)=>i),words=new Uint32Array(size).fill(0xffffffff);let n=size;
  for(const f of filt){let m=0;for(let j=0;j<n;j++){const i=live[j],w=words[i]&f.words[(r+32*i*f.m)%f.p];if(w){live[m++]=i;words[i]=w;}}n=m;if(!n)break;}
  for(let j=0;j<n;j++){const i=live[j];let w=words[i];while(w){const bit=w&-w,t=32*i+31-Math.clz32(bit);w^=bit;if(t>last)continue;const y=BigInt(r+K*t);if(y<=1n)continue;const x=(y*y-1n)/k;tested++;if(positiveSquare((1n+others[0]*x)*(1n+others[1]*x)))hits.add(String(x));}}
 }
 return {tested,positions,marks:[...hits].sort((u,v)=>BigInt(u)<BigInt(v)?-1:1)};
}
function halfConic(m,cap,smallBound,squareBound){
 const a=BigInt((m*m-5)/4),b=4n*(a+1n),D=a*(a+1n),unit=2n*a+1n,cs=new Map;
 for(const special of [true,false]){let s=special?3n:1n,z=special?3n*a+2n:a+2n;
  for(let n=0;n<=cap;n++){if(z*z-D*s*s!==3n*a+4n)throw Error("norm");const c=(a+1n)*s*s-1n,rnum=s*s-5n;
   if(c>b&&rnum%(4n*a)===0n&&rnum>0n){const nos=[(z-a*s)**2n-4n,(z+a*s)**2n-4n];if(nos.some(v=>v%(4n*a)!==0n))throw Error("neighbor divisibility");const x=nos.map(v=>v/(4n*a)).filter(v=>v>0n);
    const seed=new Set(["1",String(rnum/(4n*a)),...x.map(String)]);if(seed.size===4&&!cs.has(String(c)))cs.set(String(c),{n,orbit:special?3:1,seed:[...seed]});}
   [s,z]=[unit*s+2n*z,2n*D*s+unit*z];}
 }
 const totals={curves:0,four:0,five:0,sixOrMore:0,smallPositions:0,squarePositions:0,exactSurvivors:0},extra=[];
 for(const [sc,entry]of cs){const c=BigInt(sc),abc=[a,b,c],set=new Set(positiveInputs(abc,entry.seed,smallBound));totals.smallPositions+=smallBound;
  for(const k of [a,b]){const r=squareHeightMarks(a,b,c,k,squareBound);totals.squarePositions+=r.positions;totals.exactSurvivors+=r.tested;for(const t of r.marks)set.add(t);}
  const g=growIntegralMarks(abc,set),h=inspectHalves(abc,g.marks);for(const x of g.marks)set.add(x);for(const [x]of h.extra)set.add(x);
  totals.curves++;if(set.size===4)totals.four++;else if(set.size===5)totals.five++;else if(set.size>=6)totals.sixOrMore++;else throw Error("missing");
  if(set.size>=5)extra.push({m,n:entry.n,orbit:entry.orbit,abc:[String(a),String(b),sc],marks:[...set].sort((x,y)=>BigInt(x)<BigInt(y)?-1:1)});
 }
 return {m,cap,smallBound,squareBound,totals,extra};}
function heightControls(){let cases=0,marks=0;for(let aa=1;aa<=5;aa++)for(let bb=aa+1;bb<=9;bb++)for(let cc=bb+1;cc<=11;cc++)for(const kk of [aa,bb]){
 const nums=[aa,bb,cc],direct=[];for(let y=2;y<=123;y++){if((y*y-1)%kk)continue;const x=(y*y-1)/kk;if(positiveSquare(nums.reduce((u,i)=>u*(1n+BigInt(i)*BigInt(x)),1n)))direct.push(String(x));}
 const r=squareHeightMarks(BigInt(aa),BigInt(bb),BigInt(cc),BigInt(kk),123);if(r.marks.join()!==direct.join())throw Error("square height control");cases++;marks+=direct.length;}return {cases,marks};}

if(process.argv[2]==="controls")console.log(JSON.stringify(heightControls()));else{const v=process.argv.slice(2).map(Number);if(v.length!==4)throw Error("expected odd m, steps, input cap, square-root cap");console.log(JSON.stringify(halfConic(...v)));}
