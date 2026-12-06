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
const projectWideKernel=(()=>{function modpowBig(a,n,p){let r=1n;while(n){if(n%2n)r=r*a%p;a=a*a%p;n/=2n;}return r;}
function tonelliBig(a,p){if(!a)return 0n;if(modpowBig(a,(p-1n)/2n,p)!==1n)return null;if(p%4n===3n)return modpowBig(a,(p+1n)/4n,p);let s=0,q=p-1n;while(q%2n===0n){s++;q/=2n;}let b=2n;while(modpowBig(b,(p-1n)/2n,p)===1n)b++;let c=modpowBig(b,q,p),x=modpowBig(a,(q+1n)/2n,p),t=modpowBig(a,q,p);while(t!==1n){let v=t,i=0;while(v!==1n){v=v*v%p;i++;if(i>=s)throw Error('invalid local order')}let z=modpowBig(c,1n<<BigInt(s-i-1),p);x=x*z%p;c=z*z%p;t=t*c%p;s=i;}return x;}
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
function exactRoots(D,h){if(h===1)return [0n];let roots=[0n],m=1n;
 for(const [p,e]of factors(h)){const P=BigInt(p),k=2*e;if(D%P===0n)return [];let local;
  if(p===2){local=[1n];let d=2n;for(let j=1;j<k;j++){const r=d*2n,ext=[];for(const x of local)for(const v of [x,x+d])if((v*v-D)%r===0n)ext.push(v);local=ext;d=r;}}
  else{const v=tonelliBig(D%P,P);if(v===null)return [];let x=v,d=P,inv=invBig(2n*x%P,P);
   for(let j=1;j<k;j++){x+=d*modBig(((D-x*x)/d)*inv,P);d*=P;}local=[x,d-x];}
  const n=P**BigInt(k),iv=invBig(m%n,n),out=[];for(const u of roots)for(const v of local)out.push(u+m*modBig((v-u)*iv,n));roots=out;m*=n;if(!roots.length)break;}
 return roots;}
function projectKernel(a0,b0,d,Xmax){
 const a=BigInt(a0),b=BigInt(b0),h=b-a,den=2n*a*b,off=a+b,Hmax=den*Xmax+off,sqMax=Hmax*Hmax,D0=[...factors(a0),...factors(b0)].reduce((u,[p,e])=>e%2?u*BigInt(p):u,1n),ss=gcd(D0,d),D=D0*d/(ss*ss),marks=new Set;
 function add(H){if(H<=off||H>Hmax||(H-off)%den)return;const x=(H-off)/den,P=(1n+a*x)*(1n+b*x);if(P%d===0n&&sqrt(P/d)**2n===P/d)marks.add(x);}
 if(D===1n){const ds=[1n];for(const [p,e]of factors(b0-a0)){const n=ds.length;let t=1n;for(let j=1;j<=2*e;j++){t*=BigInt(p);for(let z=0;z<n;z++)ds.push(ds[z]*t);}}for(const u of ds){const v=h*h/u;if(v<u)continue;if((u+v)%2n===0n)add((u+v)/2n);}return [...marks];}
 const ir=sqrt(D),divs=[1];for(const [p,e] of factors(b0-a0)){const len=divs.length;let t=1;for(let i=1;i<=e;i++){t*=p;for(let j=0;j<len;j++)divs.push(t*divs[j]);}}
 const floor=(x,y)=>{const z=x/y;return x%y!==0n&&(x<0n)!==(y<0n)?z-1n:z;};
 for(const gi of divs){const g=BigInt(gi),h0=(b0-a0)/gi,m=BigInt(h0)**2n;for(const r of exactRoots(D,h0)){let P=-r,Q=m,p0=0n,p1=1n,q0=1n,q1=0n;
  for(;;){const j=floor(P+ir+(Q<0n?1n:0n),Q),p=j*p1+p0,q=j*q1+q0,V=g*q;if(D*V*V>=sqMax)break;const H=g*(m*p+r*q);if(H>off&&H*H-D*V*V===h*h)add(H);[p0,p1]=[p1,p];[q0,q1]=[q1,q];P=j*Q-P;Q=(D-P*P)/Q;}
 }}return [...marks].sort((a,b)=>a<b?-1:1);}
return projectKernel})();
function testProjection(hFirst,hLast,mMax,rad,digits){
 const primes=[];for(let k=17;k<2000;k++)if(!Array.from({length:Math.floor(Math.sqrt(k))-1},(_,i)=>i+2).some(q=>k%q===0))primes.push(k);
 const qr=primes.map(p=>{const ar=new Uint8Array(p);for(let i=0;i<p;i++)ar[i*i%p]=1;return ar;});
 const rows=[],extra=[],unknown=[];const limit=10n**BigInt(digits);
 for(let h=hFirst;h<=hLast;h+=2)for(let m=0;m<=mMax;m++){
 const r=fixedHeightFamily(h,m),A=r.a/r.h,B=r.b/r.h,first=r.start-BigInt(rad)*r.a,count=rad*2+1;
 if(A>=BigInt(Number.MAX_SAFE_INTEGER)||B>=BigInt(Number.MAX_SAFE_INTEGER))throw Error('large coefficients');
 const xs=projectWideKernel(Number(A),Number(B),1n,limit);if(xs.some(x=>x<=0n||x>limit||!square((1n+A*x)*(1n+B*x))))throw Error('invalid projection');
 const classes=xs.filter(x=>!square(1n+A*x)).length;
 const cards=primes.slice(0,40).map((p,q)=>({p,qr:qr[q],c:mpowResidues(r,first,r.a,count,p),x:xs.map(x=>Number(x%BigInt(p)))}));
 let known=0,pairs=0,firstSurvivors=0,models=0;
 for(let t=0;t<count;t++){const j=first+BigInt(t)*r.a;if(j===0n||j===-1n)continue;models++;
 for(let k=0;k<xs.length;k++){pairs++;let ok=true;for(const v of cards){if(!v.qr[(1+v.c[t]*v.x[k])%v.p]){ok=false;break}}
 if(!ok)continue;firstSurvivors++;for(let q=40;q<primes.length&&ok;q++){const p=primes[q],x=Number(xs[k]%BigInt(p)),c=mpowResidues(r,j,1n,1,p)[0];if(!qr[q][(1+c*x)%p])ok=false}
 if(!ok)continue;const hit={h,m,j:String(j),x:String(xs[k])};
 if(j< -1600n||j>1600n){unknown.push(hit);continue;}const src=concrete(r,j),prod=1n+xs[k]*BigInt(src.abc[2]);if(!square(prod))continue;
 if(src.marks.includes(hit.x))known++;else extra.push({...hit,...src,root:String(isqrt(prod*(1n+A*xs[k])*(1n+B*xs[k])))});
 }}
 rows.push({h,m,models,projected:xs.length,nonindividual:classes,pairs,firstSurvivors,known});}
 return {hFirst,hLast,mMax,rad,digits,rows,extra,unknown};
}function enumerateMZero(hmax){
 const rows=[];let pairs=0,squareclasses=0,possibilities=0,ordinary=0;
 function isqrtSmall(n){let x=Math.floor(Math.sqrt(n));while((x+1)*(x+1)<=n)x++;while(x*x>n)x--;return x}
 for(let h=3;h<=hmax;h+=2){
 const b=4*(h*h+1),delta=b-1;let r=delta,ds=[1];for(let p=2;p*p<=r;p+=(p===2?1:2))if(r%p===0){while(r%p===0)r/=p;ds=ds.concat(ds.map(d=>d*p));}if(r>1)ds=ds.concat(ds.map(d=>d*r));pairs++;
 for(const d of ds){squareclasses++;const limit=isqrtSmall(Math.floor(delta/(4*d)));for(let p=1;p<=limit;p++){
 possibilities++;const s=b*p*p-delta/d;if(s<=0)continue;if(!Number.isSafeInteger(s))throw Error('integer range');
 const q=isqrtSmall(s);if(q*q!==s)continue;const x=d*p*p-1;
 if(x===0){ordinary++;continue;}if(BigInt(1+x)*BigInt(1+b*x)!==(BigInt(d)*BigInt(p)*BigInt(q))**2n)throw Error('primitive seed');rows.push({h,d,p,q,x});}}}
 return {hmax,pairs,squareclasses,possibilities,ordinary,rows};
}function testOtherSeeds(seeds,radius,cap){
 const ps=[];for(let p=17;p<2000;p++)if(!Array.from({length:Math.floor(Math.sqrt(p))-1},(_,i)=>i+2).some(q=>p%q===0))ps.push(p);
 const qr=ps.map(p=>{const t=new Uint8Array(p);for(let i=0;i<p;i++)t[i*i%p]=1;return t;});
 let models=0,positions=0,small=0;const known=[],extra=[],unknown=[];
 for(const seed of seeds){
 const r=fixedHeightFamily(seed.h,0),first=r.start-BigInt(radius)*r.a,count=2*radius+1;
 const rec=ps.slice(0,34).map((p,q)=>{const P=BigInt(p),a=Number(r.a%P),b=Number(r.b%P),N=Number(r.N%P),xs=new Uint16Array(2*cap+1);
 for(const sg of [-1,1]){let x=seed.p%p,y=seed.q%p;for(let i=0;i<=cap;i++){xs[cap+sg*i]=(x*x-1+p)%p;
 [x,y]=[((N*x+sg*a*y)%p+p)%p,((N*y+sg*b*x)%p+p)%p];}}
 return {p,qr:qr[q],xs,cs:mpowResidues(r,first,r.a,count,p)};});
 for(let t=0;t<count;t++){const j=first+BigInt(t)*r.a;if(j===0n||j===-1n)continue;models++;
 for(let i=-cap;i<=cap;i++){positions++;let ok=true;for(const v of rec){if(!v.qr[(1+v.cs[t]*v.xs[i+cap])%v.p]){ok=false;break}}
 if(!ok)continue;small++;for(let z=34;z<ps.length&&ok;z++){
 const p=ps[z],pp=BigInt(p),n=Number(r.N%pp),D=(n*n-1+p)%p,[T,S]=qpower(n,D,BigInt(i),p),xP=(T*(seed.p%p)+Number(r.a%pp)*S*(seed.q%p))%p,x=(xP*xP-1+p)%p,C=mpowResidues(r,j,1n,1,p)[0];if(!qr[z][(1+C*x)%p])ok=false;
 }
 if(!ok)continue;const hit={h:seed.h,j:String(j),i,seed:seed.x};
 if(j< -1700n||j>1700n||i< -1700||i>1700){unknown.push(hit);continue;}
 const src=concrete(r,j);let P=BigInt(seed.p),Q=BigInt(seed.q),sg=i<0?-1n:1n;
 for(let v=0;v<Math.abs(i);v++)[P,Q]=[r.N*P+sg*r.a*Q,r.N*Q+sg*r.b*P];
 const x=P*P-1n,Z=1n+BigInt(src.abc[2])*x,y=isqrt(Z);if(y*y!==Z)continue;
 if(src.marks.includes(String(x)))known.push(hit);else extra.push({...hit,...src,x:String(x),root:String(P*Q*y)});
 }}}
 return {radius,cap,seeds:seeds.length,models,positions,small,known,extra,unknown};
}function localControls(){const records=[];for(let h=3;h<=11;h+=2)for(let m=0;m<=2;m++){const q=fixedHeightFamily(h,m),A=q.a/q.h,B=q.b/q.h;
 const list=projectWideKernel(Number(A),Number(B),1n,10n**120n),subset=new Set(list.filter(x=>x<=100000n).map(String));
 for(let x=1n;x<=100000n;x++){if(square((1n+A*x)*(1n+B*x))!==subset.has(String(x)))throw Error('direct projection differs');}
 records.push([h,m,list.length,subset.size]);}return records;}
const pc=localControls(),rr=testProjection(3,51,24,64,500),seeds=enumerateMZero(6001);
console.log(JSON.stringify({direct:pc,projection:rr.rows.map(q=>[q.h,q.m,q.projected,q.nonindividual,q.pairs,q.firstSurvivors,q.known]),exceptional:rr.extra,unresolved:rr.unknown,allSeeds:seeds,extraOrbits:testOtherSeeds(seeds.rows,64,20000)},null,2));
