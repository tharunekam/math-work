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
function reducedWeighted(amin,amax,bmax,Mmax,seedLimit,steps,smallBound){
 const lim=1+bmax*Mmax,ker=new Uint32Array(lim+1).fill(1);for(const p of primes(lim)){for(let j=p;j<=lim;j+=p)ker[j]*=p;for(let v=p*p,h=2;v<=lim;v*=p,h++)for(let j=v;j<=lim;j+=v)ker[j]=h%2?ker[j]*p:ker[j]/p;}
 const xor=(a,b)=>(a/gcd(a,b))*(b/gcd(a,b)),models=new Map,stats={parameters:0,local:0,reduced:0,reducedSeeds:0,overBound:0,orbitSteps:0,produced:0,nontrivial:0};
 for(let aa=amin;aa<=amax;aa++)for(let bb=aa+1;bb<=bmax;bb++)for(const [a0,b0] of [[aa,bb],[bb,aa]]){
  const pg=[16,27,25,7,11,13,17,19];const masks=pg.map(p=>{const sq=Array.from({length:p},(_,i)=>i*i%p);const z=Array.from({length:p},()=>new Uint8Array(p));for(let e=0;e<p;e++)for(let f=0;f<p;f++){
   const se=new Set(sq.map(k=>k*e%p)),sf=new Set(sq.map(k=>k*f%p));for(let x=0;x<p;x++)if(se.has((1+a0*x)%p)&&sf.has((1+b0*x)%p)){z[e][f]=1;break;}}return z;});
  const a=BigInt(a0),b=BigInt(b0);for(let m=1;m<=Mmax;m++){stats.parameters++;const F=ker[1+b0*m],E=xor(xor(ker[b0*m],F),ker[1+a0*m]);if(E===1&&F===1)continue;
   if(gcd(E,a0)!==1||gcd(F,b0)!==1||(b0-a0)%gcd(E,F)||pg.some((p,i)=>!masks[i][E%p][F%p]))continue;stats.local++;
   const M=BigInt(m),e=BigInt(E),f=BigInt(F),d=f*(1n+a*M),num=sqrt(e*b*M*d);if(num*num!==e*b*M*d)throw Error("ratio");const h=gcd(num,d),p=num/h,q=d/h,nn=M*q*q*(b-a);if(nn%f)continue;const N=nn/f,absN=N<0n?-N:N;if(absN>BigInt(seedLimit)**2n){stats.overBound++;continue;}stats.reduced++;const L=Number(absN),t=a0*m,unit=2n*a*M+1n,zMax=Math.floor(Math.sqrt(L));
   for(let i=0;i<=zMax;i++){const k=N>0n?L+t*i*i:(t+1)*i*i+L,den=N>0n?t+1:t;if(k%den)continue;const z=Math.round(Math.sqrt(k/den));if(z*z!==k/den)continue;stats.reducedSeeds++;const initH=BigInt(N>0n?z:i),initV=BigInt(N>0n?i:z);
    for(const sign of [-1n,1n]){let H=initH,V=sign*initV;
     for(let j=0;j<steps;j++){const H0=H,V0=V,S=H+V;[H,V]=[unit*H+2n*a*M*V,2n*(a*M+1n)*H+unit*V];stats.orbitSteps++;
      if(H0%p||H%p||V0%q||V%q)continue;const X=e*(H0/p)**2n-1n,Y=e*(H/p)**2n-1n,Cn=f*(1n+a*M)*S*S-q*q,Cd=M*q*q;if(X<=0n||Y<=0n||X===Y||X%a||Y%a||Cn%Cd)continue;const c=Cn/Cd;if(c<=BigInt(bb))continue;stats.produced++;const G=gcd(gcd(a,b),c),abc=[BigInt(aa)/G,BigInt(bb)/G,c/G],key=abc.join(',');let row=models.get(key);if(!row){row={abc:abc.map(String),presentation:[a0,b0,m,E,F,i,z,Number(sign),j],seed:new Set};models.set(key,row);}
      for(const x of [M,X/a,Y/a])row.seed.add(String(G*x));const rn=G*(c-a-b);if(rn>0n&&rn%(a*b)===0n)row.seed.add(String(rn/(a*b)));
     }
    }
   }
  }
 }
 const hist={},rich=[],strong=[];for(const row of models.values()){const abc=row.abc.map(BigInt),seed=[...row.seed],ms=positiveInputs(abc,seed,smallBound);let all=ms;if(ms.length>=4){const g=growIntegralMarks(abc,ms),h=inspectHalves(abc,g.marks);all=[...new Set([...g.marks,...h.extra.map(z=>z[0])])].sort((x,y)=>BigInt(x)<BigInt(y)?-1:1);}
  hist[all.length]=(hist[all.length]||0)+1;if(all.length>=4){const out={abc:row.abc,presentation:row.presentation,marks:all};strong.push(out);if(all.length>=5)rich.push(out);}}
 return {amin,amax,bmax,Mmax,seedLimit,steps,stats,models:models.size,hist,strong,rich};}

const v=process.argv.slice(2).map(Number);if(v.length!==7)throw Error("expected aMin aMax bMax MMax reducedBound orbitSteps xBound");console.log(JSON.stringify(reducedWeighted(...v)));
