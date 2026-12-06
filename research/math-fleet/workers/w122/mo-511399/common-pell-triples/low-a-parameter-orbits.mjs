function isqrt(n) {
  if (n < 0n) throw Error("negative radicand");
  if (n < 2n) return n;
  let y = 1n << BigInt((n.toString(2).length + 1) >> 1);
  for (;;) {
    const z = (y + n / y) >> 1n;
    if (z >= y) return y;
    y = z;
  }
}
function square(n) { const q = isqrt(n); return q*q === n; }
function gcd(a,b) { while (b) [a,b]=[b,a%b]; return a<0n ? -a : a; }
function fixedHeightFamily(h,m){
 h=BigInt(h);m=BigInt(m);if(h<1n||h%2n===0n||m<0n)throw Error('parameter');
 const z=2n*h*h+1n+4n*h**4n*m;
 const a=h+2n*h*m*(2n*h*h+1n)+4n*h**5n*m*m,b=4n*h*(a*h+1n),N=2n*a*h+1n;
 const start=(h-1n)/2n+h**3n*m;
 if(gcd(a,b)!==h||N*N!==a*b+1n||1n+b*h!==z*z||4n*h*start*start+(4n*h+2n)*start+1n!==a*h*h)throw Error('family');
 return {h,m,z,a,b,N,start};
}
function concrete(row,index){
 const {h,a,b,N}=row,j=BigInt(index),d=a*b;
 let k=j<0n?-j:j,T=1n,S=0n,X=N,Y=1n;
 while(k){if(k%2n)[T,S]=[T*X+d*S*Y,T*Y+S*X];k/=2n;if(k)[X,Y]=[X*X+d*Y*Y,2n*X*Y]}
 if(j<0n)S=-S;
 const P=T+a*S,Q=T+b*S;
 const u=(P*P-1n)/a,v=((N*P+a*Q)**2n-1n)/a,w=N*u+P*Q;
 const C=a+b+2n*(N+1n)*w;
 if(w*w!==1n+u*v||w%a||gcd(gcd(a,b),C)!==h)throw Error('ladder');
 const abc=[a/h,b/h,C/h],marks=[h*h,h*u,h*v,w/a];
 if(new Set(marks).size!==4||marks.some(x=>x<=0n)||abc.some(x=>x<=0n))return null;
 for(const x of marks)if(!square(abc.reduce((s,A)=>s*(1n+A*x),1n)))throw Error('mark');
 return {abc:abc.map(String),marks:marks.map(String)};
}
function controls(){
 const res=[];let exact=0,maxDigits=0;
 for(let h=3;h<=23;h+=2)for(let m=0;m<=3;m++){
  const row=fixedHeightFamily(h,m);for(let k=-2;k<=2;k++){
   const j=row.start+BigInt(k)*row.a;if(j>1300n||j< -1300n)continue;
   const out=concrete(row,j);if(!out)continue;
   const digits=out.abc[2].length;maxDigits=Math.max(digits,maxDigits);exact++;
   if(digits<=35)res.push({h,m,k,j:String(j),...out});
  }
 }
 return {exact,maxDigits,shortExamples:res};
}function mm(A,B,n){
 const [a,b,c,d,e,f]=A,[g,h,i,j,k,l]=B;
 return [(a*g+b*j)%n,(a*h+b*k)%n,(a*i+b*l+c)%n,(d*g+e*j)%n,(d*h+e*k)%n,(d*i+e*l+f)%n];
}
function jumpRow(exponent,L,C,n){
 let e=exponent<0n?-exponent:exponent,M=exponent<0n?[0,1,0,n-1,L,C]:[L,n-1,C,1,0,0],R=[1,0,0,0,1,0];
 while(e){if(e%2n)R=mm(R,M,n);e/=2n;if(e)M=mm(M,M,n)}return R;
}
function mpowResidues(row,first,step,count,p){
 const {a,b,h,N}=row,n=p*Number(h),bp=BigInt(n),N0=Number(N%bp),K=(4*N0*N0-2+n)%n,C=2*N0*Number((a+b)%bp)%n;
 const M=jumpRow(first,K,C,n),J=jumpRow(step,K,C,n);
 let v=(M[0]-M[1]+M[2]+n)%n,w=(M[3]-M[4]+M[5]+n)%n;
 const A=Number((a/h)%BigInt(p)),B=Number((b/h)%BigInt(p)),hn=Number(h),z=Number((4n*(a*h+1n))%BigInt(p)),out=[];
 for(let i=0;i<count;i++){
   if(v%hn!==0)throw Error("modular divisibility");
   out.push((A+B+z*(v/hn))%p);
   [v,w]=[(J[0]*v+J[1]*w+J[2])%n,(J[3]*v+J[4]*w+J[5])%n];
 }
 return out;
}
function rawTables(ps,cap){
 return ps.map(p=>{
  const qr=new Uint8Array(p);for(let j=0;j<p;j++)qr[j*j%p]=1;
  return Array.from({length:p},(_,a)=>{
   const neg=new Int32Array(Math.ceil(cap/32)),zero=new Int32Array(neg.length);let y=1;
   for(let k=0;k<neg.length*32;k++){y+=a;if(y>=p)y-=p;const mask=1<<(k%32);if(!y)zero[k>>5]|=mask;else if(!qr[y])neg[k>>5]|=mask}
   return [neg,zero];
  });
 });
}
function scanHuge(hMax,mMax,radius,cap){
 const ps=[];for(let i=17;i<200;i++)if(!Array.from({length:Math.floor(Math.sqrt(i))-1},(_,k)=>k+2).some(k=>i%k===0))ps.push(i);
 const tabs=rawTables(ps,cap),extraPrimes=[];for(let i=211;i<2000;i++)if(!Array.from({length:Math.floor(Math.sqrt(i))-1},(_,k)=>k+2).some(k=>i%k===0))extraPrimes.push(i);
 const qq=extraPrimes.map(p=>{const ar=new Uint8Array(p);for(let i=0;i<p;i++)ar[i*i%p]=1;return ar});
 let parameters=0,curves=0,entry=0,firstSurvivors=0,rescreened=0,verifiedControls=0,unresolved=[],positives=[];
 for(let h=3;h<=hMax;h+=2)for(let m=0;m<=mMax;m++){
  const row=fixedHeightFamily(h,m),{a,b,start}=row,A=a/BigInt(h),B=b/BigInt(h),jmin=start-BigInt(radius)*a,count=2*radius+1;parameters++;
  const per=ps.map((p,i)=>{const table=tabs[i],ta=table[Number(A%BigInt(p))],tb=table[Number(B%BigInt(p))],z=new Int32Array(ta[0].length),s=new Int32Array(z.length);
   for(let k=0;k<s.length;k++){s[k]=ta[0][k]^tb[0][k];z[k]=ta[1][k]|tb[1][k]}
   return {table,s,z,cs:mpowResidues(row,jmin,a,count,p)};
  });
  for(let i=0;i<count;i++){
   const j=jmin+BigInt(i)*a;if(j===0n||j===-1n)continue;
   curves++;
   const cdata=per.map(p=>p.table[p.cs[i]]);
   for(let l=0;l<Math.ceil(cap/32);l++){
    let mask=-1;
    for(let o=0;mask&&o<ps.length;o++)mask&=~(per[o].s[l]^cdata[o][0][l])|per[o].z[l]|cdata[o][1][l];
    while(mask){const b=mask&-mask;mask^=b;const x=1+l*32+31-Math.clz32(b);if(x>cap)continue;
     if(x===h*h){verifiedControls++;continue}
     firstSurvivors++;let pass=true;
     for(let q=0;q<extraPrimes.length&&pass;q++){const p=extraPrimes[q],pB=BigInt(p),c=mpowResidues(row,j,1n,1,p)[0],z=x%p;
       const f=((1+Number(A%pB)*z)%p)*((1+Number(B%pB)*z)%p)%p*((1+c*z)%p)%p;
       if(!qq[q][f])pass=false;
     }
     if(!pass){rescreened++;continue}
     if(j< -3000n||j>3000n){unresolved.push({h,m,j:String(j),x});continue}
     const s=concrete(row,j);if(!s)throw Error("invalid source");
     if(s.marks.includes(String(x)))continue;
     const [A1,B1,C1]=s.abc.map(BigInt),z=BigInt(x),n=(1n+A1*z)*(1n+B1*z)*(1n+C1*z);
     if(square(n))positives.push({h,m,j:String(j),x,root:String(isqrt(n)),abc:s.abc,marks:s.marks});
    }
   }
  }
 }
 return {hMax,mMax,radius,cap,parameters,curves,positions:curves*cap,firstSurvivors,rescreened,verifiedControls,unresolved,positives};
}function qpower(N,d,n,p){let k=n<0n?-n:n,t=1,s=0,x=N%p,y=1;
 while(k){if(k%2n)[t,s]=[(t*x+d*s*y)%p,(t*y+s*x)%p];k/=2n;if(k)[x,y]=[(x*x+d*y*y)%p,2*x*y%p]}return [t,n<0n?(p-s)%p:s];
}
function qxy(row,n,p){
 const P=BigInt(p),a=Number(row.a%P),b=Number(row.b%P),N=Number(row.N%P),[t,s]=qpower(N,(N*N-1+p)%p,n,p);
 return [(t+a*s)%p,(t+b*s)%p]
}
const sqrt=isqrt;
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
function rareParameters(limit){
 const sp=new Int32Array(limit+1);for(let p=2;p<=limit;p++)if(!sp[p])for(let n=p;n<=limit;n+=p)if(!sp[n])sp[n]=p;
 function inv(a,n){let m=n,x=0n,y=1n;while(a){const q=m/a;[a,m]=[m-q*a,a];[x,y]=[y,x-q*y]}return (x%n+n)%n;}
 let tested=0,controls=0,residues=0;const rare=[];
 for(let hi=3;hi<=limit;hi+=2){const h=BigInt(hi),base=1n+2n*h*h,max=2n*h**3n,mod=2n*h**4n;let rest=hi,M=2n,roots=[1n];tested++;
 while(rest>1){const p=sp[rest];let pp=1n;while(rest%p===0){rest/=p;pp*=BigInt(p)} const P=pp**4n,iv=inv(M%P,P),next=[];
 for(const prior of roots)for(const sign of [-1n,1n])next.push(prior+M*(((sign*base-prior)*iv%P+P)%P));roots=next;M*=P;}
 if(M!==mod)throw Error('bad modulus');residues+=roots.length;
 for(const z of roots){if(z>max||z<=2n*h)continue;
 const n=z*z-4n*h*h-1n,k=4n*h**4n;if(n%k!==0n)throw Error('residue does not give integer A');
 const a=n/k;if(a===1n){controls++;continue}if(a>1n&&a<h*h)rare.push({h:hi,A:String(a),B:String(4n*(h*h*a+1n)),z:String(z)});
 }}
 return {limit,tested,controls,residues,rare};}function regularRoots(row){
 const h=BigInt(row.h),A=BigInt(row.A),z=BigInt(row.z),a=h*A;
 function inv(t,n){const mod=(u,n)=>(u%n+n)%n;t=mod(t,n);let m=n,x=0n,y=1n;while(t){const q=m/t;[t,m]=[m-q*t,t];[x,y]=[y,x-q*y]}if(m!==1n)throw Error('nonunit');return mod(x,n);}
 const fac=new Map;for(let n0 of [h,A]){let n=n0;for(let p=3n;p*p<=n;p+=2n)if(n%p===0n){let e=0;while(n%p===0n){n/=p;e++}fac.set(p,(fac.get(p)||0)+e)}if(n>1n)fac.set(n,(fac.get(n)||0)+1);}
 let roots=[0n],M=1n,complete=true;const f=j=>4n*h*j*(j+1n)+2n*j+1n;
 for(const [p,e]of fac){const P=p**BigInt(e);let local;
 if(h%p===0n){let H=p,j=(p-1n)/2n;for(let i=1;i<e;i++){j+=H*((-(f(j)/H)*inv(8n*h*j+4n*h+2n,p)%p+p)%p);H*=p}local=[j];}
 else{let V=0,zz=z;while(zz%p===0n){zz/=p;V++}const off=2n*h+1n,iv=inv(4n*h,P);
 if(V&&e>1)complete=false;
 local=[...new Set([z,-z].map(v=>(((v-off)*iv%P+P)%P).toString()))].map(BigInt);}
 const iv=inv(M,P),next=[];for(const t of roots)for(const q of local)next.push(t+M*(((q-t)*iv%P+P)%P));roots=next;M*=P;}
 if(M!==a||roots.some(j=>f(j)%a!==0n))throw Error('invalid root');
 return {complete,mod:String(a),roots:roots.map(v=>String(v*2n>a?v-a:v))};
}function searchRare(rows,rad,cap){
 const primes=[];for(let p=17;p<2000;p++)if(!Array.from({length:Math.floor(Math.sqrt(p))-1},(_,i)=>i+2).some(q=>p%q===0))primes.push(p);
 const earlyLimit=36,qr=primes.map(p=>{const v=new Uint8Array(p);for(let x=0;x<p;x++)v[x*x%p]=1;return v;});
 const tab=primes.slice(0,earlyLimit).map((p,idx)=>Array.from({length:p},(_,a)=>{
 const minus=new Int32Array(p),zero=new Int32Array(p);let x=1;
 for(let word=0;word<p;word++)for(let b=0;b<32;b++){x+=a;if(x>=p)x-=p;if(!x)zero[word]|=1<<b;else if(!qr[idx][x])minus[word]|=1<<b}return [minus,zero];}));
 function invert(v,p){let a=v,r=1,n=p-2;while(n){if(n%2)r=r*a%p;a=a*a%p;n=Math.floor(n/2)}return r;}
 function Cr(h,A,B,j,pr){const p=BigInt(pr),a=h*A,b=h*B,N=2n*h*h*A+1n,n=Number(N%p),ab=Number((a*b)%p);
 const [t,s]=qpower(n,ab,j,pr),l=(t+(n+1)*s)%pr,w=((n+1)*t+ab*s)%pr;
 return ((l*((Number((a+b)%p)*l+2*w)%pr))%pr)*invert(Number(h%p),pr)%pr;
 }
 const tr=[];let models=0,positions=0,initial=0,verified=0;const extra=[],unknown=[];
 for(const row of rows){const h=BigInt(row.h),A=BigInt(row.A),B=BigInt(row.B),raw={h,a:h*A,b:h*B,N:2n*h*h*A+1n},roots=regularRoots(row),mm=BigInt(roots.mod);let local=0;
 for(const offset of roots.roots)for(let k=-rad;k<=rad;k++){const j=BigInt(offset)+BigInt(k)*mm;
 const masks=primes.slice(0,earlyLimit).flatMap((p,i)=>{
 const pp=BigInt(p);if(h%pp===0n)return [];
 const [am,az]=tab[i][Number(A%pp)],[bm,bz]=tab[i][Number(B%pp)],[cm,cz]=tab[i][Cr(h,A,B,j,p)],x=new Int32Array(p);
 for(let v=0;v<p;v++)x[v]=~(am[v]^bm[v]^cm[v])|az[v]|bz[v]|cz[v];return [{p,x}];
 });models++;local++;positions+=cap;
 for(let word=0;word<Math.ceil(cap/32);word++){
 let mask=-1;for(const t of masks){mask&=t.x[word%t.p];if(!mask)break}
 while(mask){const b=mask&-mask;mask^=b;const x=32*word+32-Math.clz32(b);if(x>cap)continue;initial++;
 if(BigInt(x)===h*h){verified++;continue;}
 let ok=true;for(let i=earlyLimit;i<primes.length&&ok;i++){
 const p=primes[i],pp=BigInt(p);if(h%pp===0n)continue;const c=Cr(h,A,B,j,p),t=x%p,v=(1+Number(A%pp)*t)%p*((1+Number(B%pp)*t)%p)%p*((1+c*t)%p)%p;if(!qr[i][v])ok=false;}
 if(!ok)continue;const candidate={h:row.h,j:String(j),x};
 if(j< -2000n||j>2000n){unknown.push(candidate);continue;}
 const src=concrete(raw,j),xx=BigInt(x),F=(1n+A*xx)*(1n+B*xx)*(1n+BigInt(src.abc[2])*xx);if(square(F)&&!src.marks.includes(String(x)))extra.push({...candidate,...src,root:String(isqrt(F))});
 }}}
 tr.push({h:row.h,A:row.A,residues:roots.roots,complete:roots.complete,models:local});}
 return {rad,cap,rows:tr,models,positions,initial,verified,extra,unknown};
}const universe=rareParameters(1000000),seeds=[];
for(const q of universe.rare){const h=BigInt(q.h),a=BigInt(q.A),b=BigInt(q.B),list=[];let last=0;
 for(let x=1n;a*x<h*h;x++){last++;if(square((1n+a*x)*(1n+b*x)))list.push(String(x));}seeds.push([q.h,q.A,last,list]);}
const raw={h:15n,a:645n,b:580560n,N:19351n},first=concrete(raw,-23n),group=[];
for(const j of [-1313,-1043,-668,-398,-23,247,622,892,1267]){const src=concrete(raw,BigInt(j)),abc=src.abc.map(BigInt),closed=growIntegralMarks(abc,src.marks),half=inspectHalves(abc,closed.marks);
 group.push({j,digits:src.abc[2].length,extra:closed.added,half});}
console.log(JSON.stringify({parameterSearch:universe,reducedSeeds:seeds,first,interval:searchRare(universe.rare,32,262144),group},null,2));
