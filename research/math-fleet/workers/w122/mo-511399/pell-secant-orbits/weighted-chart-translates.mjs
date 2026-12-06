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
function combine(parts){const out=new Map;for(const v of parts)for(const [p,e] of factors(v))out.set(p,(out.get(p)||0)+e);return [...out];}
function byClass(x,y,dxps,dyps,Cmax,minimum){
 const dx=dxps.reduce((u,p)=>u*BigInt(p),1n),dy=dyps.reduce((u,p)=>u*BigInt(p),1n),kfs0=new Map(combine([y,y-x])),Dfac=new Map(combine([x,y]));for(const p of dxps){kfs0.set(p,(kfs0.get(p)||0)+1);Dfac.set(p,(Dfac.get(p)||0)+1);}for(const p of dyps)Dfac.set(p,(Dfac.get(p)||0)+1);const kfs=[...kfs0],K=dx*BigInt(y)*BigInt(y-x),D=[...Dfac].reduce((s,[p,e])=>e%2?s*BigInt(p):s,1n);
 const Y=BigInt(y),X=BigInt(x),d=BigInt(dx),e=BigInt(dy),hy=Y*d,cap=hy*sqrt((1n+X*Cmax)/d),cap2=cap*cap,hit=new Set;let streams=0;
 function add(H){if(H>cap||H%hy||H<=0n)return;const s=H/hy,T=d*s*s-1n;if(T%X)return;const c=T/X;if(c<=minimum||c>Cmax)return;const F=1n+c*Y;if(F%e)return;const u=sqrt(F/e);if(F!==e*u*u)return;hit.add(String(c));}
 if(D===1n){const ds=[1n];for(const [p,e]of kfs){const len=ds.length;let z=1n;for(let j=1;j<=e;j++){z*=BigInt(p);for(let k=0;k<len;k++)ds.push(ds[k]*z);}}for(const u of ds){const v=K/u;if(u>v||(u+v)%2n)continue;add((u+v)/2n);}}
 else{const ir=sqrt(D);function walk(i,g,fs){if(i<kfs.length){const [p,e]=kfs[i];let gg=g;for(let j=0;j<=Math.floor(e/2);j++){walk(i+1,gg,[...fs,[p,e-2*j]]);gg*=BigInt(p);}return;}const N=K/(g*g);for(const r of rootsGeneral(D,fs)){streams++;let P=-r,Q=N,p0=0n,p1=1n,q0=1n,q1=0n;for(;;){const z=P+ir+(Q<0n?1n:0n);let k=z/Q;if(z%Q!==0n&&(z<0n)!==(Q<0n))k--;const p=k*p1+p0,q=k*q1+q0,V=g*q;if(D*V*V>cap2)break;const H=g*(N*p+r*q);if(H>0n&&H*H-D*V*V===K)add(H);[p0,p1]=[p1,p];[q0,q1]=[q1,q];P=k*Q-P;Q=(D-P*P)/Q;}}}walk(0,1n,[]);}
 return {cs:[...hit],streams};}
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
function weighted(xMax,aDigits,smallBound){
 const cap=10n**BigInt(aDigits),rows=new Map,quart=new Map;let inputPairs=0,basePairs=0,charts=0,integralPairs=0,withFixed=0,bothFixed=0,rawFour=0;
 const gcdAbs=(a,b)=>{if(a<0n)a=-a;if(b<0n)b=-b;return gcd(a,b);};
 const sq=n=>n>=0n&&sqrt(n)**2n===n;
 for(let x=1;x<xMax;x++)for(let y=x+1;y<=xMax;y++){const X=BigInt(x),Y=BigInt(y);inputPairs++;const ps=factors(y-x).map(z=>z[0]),flat=[];
  for(let mask=0;mask<2**ps.length;mask++){const D=ps.filter((_,j)=>mask&(1<<j)),d=D.reduce((v,p)=>v*BigInt(p),1n),arr=byClass(x,y,D,D,cap,0n).cs;for(const sn of arr){const a=BigInt(sn);flat.push({a,d,A:sqrt((1n+a*X)/d),T:sqrt((1n+a*Y)/d)});}}
  flat.sort((l,r)=>l.a<r.a?-1:1);
  for(let i=0;i<flat.length;i++)for(let j=i+1;j<flat.length;j++){const {a,d,A,T}=flat[i],{a:b,d:e,A:U,T:V}=flat[j];if(d===1n&&e===1n)continue;basePairs++;
   for(const sA of [-1n,1n])for(const sU of [-1n,1n]){let p=sU*V-U,q=A+sA*T;if(!p||!q)continue;const g=gcdAbs(p,q);p/=g;q/=g;if(q<0n){p=-p;q=-q;}const S=q*U+p*A,ell=d*b*q*q-a*e*p*p;
    for(const chart of [1,2]){charts++;const den=chart===1?e*p*p:d*q*q,cn=chart===1?a*den+d*b*(e*S*S-q*q):b*den+a*e*(d*S*S-p*p);if(cn<=0n||cn===a*den||cn===b*den)continue;const div=gcdAbs(gcdAbs(a*den,b*den),cn),sh=den/gcdAbs(den,div);
      if(X%sh||Y%sh)continue;integralPairs++;
      const z1=X*div/den,z2=Y*div/den,co=[a*den/div,b*den/div,cn/div].sort((p,q)=>p<q?-1:1);
      const vals=new Set([String(z1),String(z2)]),add=(N,Q)=>{if(Q<0n){Q=-Q;N=-N;}N*=div;Q*=den;if(Q&&N>0n&&N%Q===0n){const z=N/Q;if(sq(co.reduce((s,v)=>s*(1n+v*z),1n)))vals.add(String(z));}};
      // The coefficient slopes are opposite. Their potential double roots and conic branch roots give the two constant candidates.
      const fixedBefore=vals.size;if(chart===1&&ell){add(e*p*p,ell);add(a*e*p*p,b*ell);}if(chart===2&&ell){add(-d*q*q,ell);add(-b*d*q*q,a*ell);}
      if(vals.size>fixedBefore)withFixed++;if(vals.size>=4)bothFixed++;
      for(const [aa,bb,cc]of [[a*den,b*den,cn],[a*den,cn,b*den],[b*den,cn,a*den]])add((cc-aa-bb)*den,aa*bb);
      const key=co.join(',');if(vals.size>=4)rawFour++;
      let m=rows.get(key);if(!m){m={co,pts:new Set(),twist:[String(d),String(e)]};rows.set(key,m);}for(const t of vals)m.pts.add(t);
    }
   }
  }
 }
 const hist={},rich=[];let three=0;for(const [key,row]of rows){const {co,pts,twist}=row;let count=pts.size;if(count>=2){const initial=positiveInputs(co,translatePool(co,[...pts],5),8192);if(initial.length>=3)three++;const pool=initial.length>=3?positiveInputs(co,initial,smallBound):initial;if(pool.length>=4){const g=growIntegralMarks(co,translatePool(co,pool,8)),hh=inspectHalves(co,g.marks),m=[...new Set([...g.marks,...hh.extra.map(z=>z[0])])].sort((p,q)=>BigInt(p)<BigInt(q)?-1:1);count=m.length;rich.push({abc:co.map(String),marks:m,twist});}else count=pool.length;}
  hist[count]=(hist[count]||0)+1;}
 return {xMax,aDigits,smallBound,inputPairs,basePairs,charts,integralPairs,withFixed,bothFixed,rawFour,models:rows.size,three,hist,rich};}
const [c,d,s]=process.argv.slice(2).map(Number);console.log(JSON.stringify(weighted(c,d,s)));
