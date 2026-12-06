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
function rootsOne(D){
 if(D===1n)return [0n];let rest=D,M=1n,answers=[0n];
 function merge(p,P){let local;if(p===2n){local=[1n];let h=2n;while(h<P){const all=[];for(const x of local)for(const y of [x,x+h])if((y*y-1n)%(2n*h)===0n)all.push(y);h*=2n;local=all;}}else local=[1n,P-1n];
 function inv(a,n){let x=0n,y=1n,m=n;while(a){const q=m/a;[a,m]=[m-q*a,a];[x,y]=[y,x-q*y]}return (x%n+n)%n;}
 const v=inv(M%P,P),next=[];for(const x of answers)for(const y of local)next.push(x+M*((((y-x)*v)%P+P)%P));answers=next;M*=P;
 }
 for(let p=2n;p*p<=rest;p+=p===2n?1n:2n){if(rest%p)continue;let P=1n;while(rest%p===0n){rest/=p;P*=p}merge(p,P)}if(rest>1n)merge(rest,rest);
 if(M!==D||answers.some(q=>(q*q-1n)%D))throw Error('root-of-one decomposition');return answers;
}
function scanCRT(hmax,mmax,rad,turns){
 const primes=[];for(let k=17;k<2000;k++)if(!Array.from({length:Math.floor(Math.sqrt(k))-1},(_,i)=>i+2).some(q=>k%q===0))primes.push(k);
 const chars=primes.map(p=>{const a=new Uint8Array(p);for(let i=0;i<p;i++)a[i*i%p]=1;return a}),nsmall=24;
 function inv(v,p){let x=1,a=v,n=p-2;while(n){if(n%2)x=x*a%p;a=a*a%p;n=Math.floor(n/2)}return x}
 let models=0,parameters=0,candidates=0,smallSurvivors=0;const known=[],extra=[],unresolved=[];
 for(let hi=3;hi<=hmax;hi+=2)for(let mi=0;mi<=mmax;mi++){
 const r=fixedHeightFamily(hi,mi),D=[r.a/r.h,r.b/r.h],roots=D.map(rootsOne),first=r.start-BigInt(rad)*r.a,count=2*rad+1;
 const offsets=D.map((b,f)=>[0,1].map(par=>{const start=(par?r.N:1n)%b,lst=[];
 for(const root of roots[f]){let res=(root-start+b)%b;if(!res)continue;if(res*2n>b)res-=b;
 for(let w=-turns;w<=turns;w++){const delta=res+BigInt(w)*b;if((delta*(2n*start+delta))%b!==0n)throw Error('unattainable residue');
 lst.push({delta,small:primes.slice(0,nsmall).map(p=>Number((delta%BigInt(p)+BigInt(p))%BigInt(p)))});}}
 return lst;}));parameters++;
 const pc=primes.slice(0,nsmall).map((p,q)=>{const a=Number(D[0]%BigInt(p)),b=Number(D[1]%BigInt(p));
 return {p,ab:[a,b],inv:[inv(a,p),inv(b,p)],cs:mpowResidues(r,first,r.a,count,p),qr:chars[q]};});
 for(let ki=0;ki<count;ki++){const j=first+BigInt(ki)*r.a;if(j===0n||j===-1n)continue;models++;
 const mid=j>=0n?j/2n:(j-1n)/2n;
 for(let near=-1;near<=1;near++){const i=mid+BigInt(near),par=Number((i%2n+2n)%2n),ss=pc.map((v,q)=>qxy(r,i,v.p));
 for(let f=0;f<2;f++)for(const sh of offsets[f][par]){
 candidates++;let good=true;for(let q=0;q<nsmall&&good;q++){const t=pc[q],p=t.p;if(!t.ab[f])continue;
 const v=(ss[q][f]+sh.small[q])%p,x=((v*v-1+p)%p)*t.inv[f]%p;
 if(!t.qr[(1+t.ab[1-f]*x)%p*((1+t.cs[ki]*x)%p)%p])good=false;
 }if(!good)continue;smallSurvivors++;
 for(let q=nsmall;q<primes.length&&good;q++){const p=primes[q],pp=BigInt(p),d=Number(D[f]%pp);if(!d)continue;
 const S=qxy(r,i,p)[f],shift=Number((sh.delta%pp+pp)%pp),v=(S+shift)%p,x=((v*v-1+p)%p)*inv(d,p)%p,c=mpowResidues(r,j,1n,1,p)[0],e=Number(D[1-f]%pp);
 if(!chars[q][(1+e*x)%p*((1+c*x)%p)%p])good=false;
 }if(!good)continue;
 const hit={h:hi,m:mi,j:String(j),i:String(i),factor:f,delta:String(sh.delta)};
 if(j< -2000n||j>2000n){unresolved.push(hit);continue;}
 const source=concrete(r,j);let P=1n,Q=1n,sg=i<0n?-1n:1n;
 for(let it=0n;it<i*sg;it++)[P,Q]=[r.N*P+sg*r.a*Q,r.N*Q+sg*r.b*P];
 const shifted=(f?Q:P)+sh.delta,x=(shifted*shifted-1n)/D[f];if((shifted*shifted-1n)%D[f])throw Error('bad exact chart');
 if(x<=0n||source.marks.includes(String(x))){known.push({...hit,x:String(x)});continue;}
 const F=source.abc.map(BigInt).reduce((v,a)=>v*(1n+a*x),1n),y=isqrt(F);if(y*y===F)extra.push({...hit,x:String(x),root:String(y),...source});
 }}}}
 return {hmax,mmax,rad,turns,parameters,models,candidates,smallSurvivors,known,extra,unresolved};
}function unshifted(hmax,mmax,rad,cap){
 const primes=[];for(let p=17;p<2000;p++)if(!Array.from({length:Math.floor(Math.sqrt(p))-1},(_,i)=>i+2).some(q=>p%q===0))primes.push(p);
 const qr=primes.map(p=>{const t=new Uint8Array(p);for(let i=0;i<p;i++)t[i*i%p]=1;return t;});
 let families=0,models=0,nontrivial=0,firstSurvivors=0,certifiedOrdinary=0;const other=[],unknown=[];
 function xs(r,p){
 const P=BigInt(p),N=Number(r.N%P),a=Number(r.a%P),b=Number(r.b%P),h=Number(r.h%P),c=2*(a+b)*h%p,K=(4*N*N-2+p)%p;
 const vals=new Uint16Array(2*cap+1);for(const e of [-1,1]){let prev=0,v=((a+b+2*e*N+2*p)*h)%p;
 for(let t=1;t<=cap;t++){vals[cap+e*t]=v;[prev,v]=[v,(K*v-prev+c+p)%p]}}return vals;
 }
 for(let h=3;h<=hmax;h+=2)for(let m=0;m<=mmax;m++){
 const r=fixedHeightFamily(h,m),first=r.start-BigInt(rad)*r.a,count=2*rad+1;families++;
 const pc=primes.slice(0,40).map((p,q)=>({p,qr:qr[q],cs:mpowResidues(r,first,r.a,count,p),xs:xs(r,p)}));
 for(let k=0;k<count;k++){const j=first+BigInt(k)*r.a;if(j===0n||j===-1n)continue;models++;
 const js=j>= -BigInt(cap+1)&&j<=BigInt(cap)?Number(j):cap+2;
 for(let i=-cap;i<=cap;i++){if(!i)continue;if(i===js||i===js+1){certifiedOrdinary++;continue}nontrivial++;
 const idx=cap+i;let ok=true;for(const q of pc){if(!q.qr[(1+q.cs[k]*q.xs[idx])%q.p]){ok=false;break}}
 if(!ok)continue;firstSurvivors++;
 for(let q=40;q<primes.length&&ok;q++){const p=primes[q],c=mpowResidues(r,j,1n,1,p)[0],x=xs(r,p)[idx];if(!qr[q][(1+c*x)%p])ok=false}
 if(!ok)continue;
 const hit={h,m,j:String(j),i};
 if(j< -2000n||j>2000n){unknown.push(hit);continue;}
 const src=concrete(r,j);let P=1n,Q=1n,sg=i<0?-1n:1n;for(let l=0;l<Math.abs(i);l++)[P,Q]=[r.N*P+sg*r.a*Q,r.N*Q+sg*r.b*P];
 const x=r.h*(P*P-1n)/r.a,F=1n+BigInt(src.abc[2])*x,y=isqrt(F);
 if(y*y===F)other.push({...hit,x:String(x),known:src.marks.includes(String(x)),abc:src.abc,marks:src.marks});
 }}}
 return {hmax,mmax,rad,cap,families,models,nontrivial,certifiedOrdinary,firstSurvivors,other,unknown};
}function verifyIdentities(amax,bmax,cap){
 let pairs=0,cases=0,positive=0,negative=0,mixed=0,zeroGap=0,zeroReflected=0;
 const extras=[];let distincts=0,verified4=0;
 for(let a0=1;a0<=amax;a0++)for(let N0=2; N0*N0<=a0*bmax+1;N0++){
 if((N0*N0-1)%a0)continue;const b0=(N0*N0-1)/a0;if(b0<=a0)continue;
 pairs++;const a=BigInt(a0),b=BigInt(b0),N=BigInt(N0),ab=a*b,delta=b-a,s=a+b,nn=4*cap+8;
 const S=Array(2*nn+1).fill(0n),T=Array(2*nn+1).fill(1n);
 for(let m=1;m<=nn;m++){S[nn+m]=T[nn+m-1]+N*S[nn+m-1];T[nn+m]=N*T[nn+m-1]+ab*S[nn+m-1];S[nn-m]=-S[nn+m];T[nn-m]=T[nn+m];}
 const V=i=>S[nn+i],U=i=>T[nn+i],L=i=>V(i)+V(i+1),W=i=>U(i)+U(i+1),height=i=>((U(i)+a*V(i))**2n-1n)/a;
 for(let i=-cap;i<=cap;i++)for(let j=-cap;j<=cap;j++){const d=j-i,t=i+j,H=s*V(i)*L(j)+L(t),M=s*L(t)+2n*W(t),G=-s*(s*V(i)+2n*U(i))*L(j)+s*L(d)-2n*W(d);
 const P=U(j)+a*V(j),Q=U(j)+b*V(j),w=N*height(j)+P*Q,C=a+b+2n*(N+1n)*w,F=1n+C*height(i);
 if(F!==H*H+1n-L(d)**2n||delta*delta*F!==G*G+delta*delta-M*M)throw Error('identity');
 const zero=L(d)**2n===1n,ref=M*M===delta*delta;
 if(zero!==(d===0||d===-1)||ref!==((b-a===2n)&&(t===-1||t===-2)))throw Error('zero-gap');
 if(zero)zeroGap++;if(ref)zeroReflected++;cases++;
 const cc= i>0&&j>0&&j<=3*i&&i<=3*j+2, I=-i,J=-j-1,neg=I>=1&&J>=1&&J<=3*I-2&&I<=3*J;
 const n=Math.abs(i),m=Math.abs(j+0.5),t0=Math.abs(i+j+0.5),opp=(i*(j+0.5)<0)&&n>=3&&m>=2.5&&n+m>=2*t0+13;
 if(cc||neg||opp){if(cc)positive++;if(neg)negative++;if(opp)mixed++;
 if(!zero&&!ref&&F>=0n&&square(F))throw Error('cone contradiction');}
 if(!zero&&!ref&&height(i)>0n&&C>0n&&C!==a&&C!==b&&F>0n&&square(F)){distincts++;
 const g=gcd(gcd(a,b),C),R=2n*g*w,A=a/g,B=b/g,D=C/g,x=g*height(i),ms=new Set([g*height(j),g*height(j+1),x]);if(R%(N-1n)===0n)ms.add(R/(N-1n));
 for(const v of [a,b])if((g*v)%(2n*(N+1n))===0n){const h=g*v/(2n*(N+1n));if(square((1n+A*h)*(1n+B*h)*(1n+D*h)))ms.add(h)}ms.delete(0n);const marks=[...ms].filter(k=>k>0n);
 for(const v of marks)if(!square((1n+A*v)*(1n+B*v)*(1n+D*v)))throw Error('false');
 if(marks.length>=4)verified4++;if(extras.length<300||marks.length>=4)extras.push({a0,b0,i,j,abc:[A,B,D].map(String),marks:marks.map(String)});}
 }}
 return {amax,bmax,cap,pairs,cases,positive,negative,mixed,zeroGap,zeroReflected,distincts,verified4,firstRemaining:extras};
}
function controlRoots() {
  for(let n=1;n<=2048;n++){
    const r=rootsOne(BigInt(n)).map(Number).sort((a,b)=>a-b);
    const direct=[];for(let a=0;a<n;a++)if((a*a-1)%n===0)direct.push(a);
    if(JSON.stringify(r)!==JSON.stringify(direct))throw Error('root set '+n);
  }return 2048;
}
console.log(JSON.stringify({identities:verifyIdentities(60,1000,12),rootSets:controlRoots(),unshifted:unshifted(51,24,64,1024),shifted:scanCRT(39,16,32,2)},null,2));
