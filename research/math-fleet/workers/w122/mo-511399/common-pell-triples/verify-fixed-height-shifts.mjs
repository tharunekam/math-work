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
function fixedResid(row,n,p){const big=BigInt(p),A=Number((row.a/row.h)%big),B=Number((row.b/row.h)%big),C=mpowResidues(row,n,1n,1,p)[0];return [A,B,C]}
function exactShift(row,j,i,fac,off){
 const source=concrete(row,j);if(!source)return null;
 const d=row.a*row.b;let k=i<0n?-i:i,t=1n,s=0n,x=row.N,y=1n;
 while(k){if(k%2n)[t,s]=[t*x+d*s*y,t*y+s*x];k/=2n;if(k)[x,y]=[x*x+d*y*y,2n*x*y]}if(i<0n)s=-s;
 const P=t+row.a*s,Q=t+row.b*s,U=(P*P-1n)/row.a,A=row.a/row.h,B=row.b/row.h,l=BigInt(off);
 const height=row.h*U+2n*l*(fac===0?P:Q)+(fac===0?A:B)*l*l;
 if(height<=0n||source.marks.includes(String(height)))return {control:true};
 const co=source.abc.map(BigInt),v=co.reduce((u,a)=>u*(1n+a*height),1n),root=isqrt(v);
 return root*root===v?{abc:source.abc,known:source.marks,x:String(height),root:String(root)}:null;
}
function shiftScan(hMax,mMax,radius,leash){
 const primes=[];for(let k=17;k<2000;k++)if(!Array.from({length:Math.floor(Math.sqrt(k))-1},(_,i)=>i+2).some(q=>k%q===0))primes.push(k);
 const char=primes.map(p=>{const a=new Uint8Array(p);for(let i=0;i<p;i++)a[i*i%p]=1;return a});
 const inv=(v,p)=>{let x=1,a=v,n=p-2;while(n){if(n%2)x=x*a%p;a=a*a%p;n=Math.floor(n/2)}return x};
 const small=28,known=[],more=[],unresolved=[];let candidates=0,passing=0,curves=0,parameters=0;
 for(let h=3;h<=hMax;h+=2)for(let m=0;m<=mMax;m++){
  const row=fixedHeightFamily(h,m),first=row.start-BigInt(radius)*row.a,count=2*radius+1;parameters++;
  const pc=primes.slice(0,small).map((p,q)=>{
   const big=BigInt(p),A=Number((row.a/row.h)%big),B=Number((row.b/row.h)%big),cs=mpowResidues(row,first,row.a,count,p),
    a=Number(row.a%big),b=Number(row.b%big),N=Number(row.N%big),D=(N*N-1+p)%p,[ta,sa]=qpower(N,D,row.a,p),fastInv=A?inv(A,p):inv(B,p);
   const vals=[];
   for(let parity=0;parity<2;parity++){
    const j=first+BigInt(parity)*row.a,i=(j>=0n?j/2n:(j-1n)/2n);
    let [P,Q]=qxy(row,i,p);
    for(let z=parity;z<count;z+=2){
     const nearby=[[(N*P-a*Q)%p,(N*Q-b*P)%p],[P,Q],[(N*P+a*Q)%p,(N*Q+b*P)%p]];
     vals[z]=nearby.map(([X,Y])=>{X=(X+p)%p;Y=(Y+p)%p;const U=((A?X*X:Y*Y)-1+p)%p*fastInv%p;return [X,Y,U]});
     [P,Q]=[(ta*P+a*sa*Q)%p,(ta*Q+b*sa*P)%p];
    }
   }
   return {A,B,cs,vals,p,qr:char[q]};
  });
  for(let k=0;k<count;k++){const j=first+BigInt(k)*row.a;if(j===0n||j===-1n)continue;curves++;const mid=j>=0n?j/2n:(j-1n)/2n;
   for(let d=-1;d<=1;d++)for(let f=0;f<2;f++)for(let l=-leash;l<=leash;l++){if(!l)continue;
    candidates++;let good=true;
    for(let q=0;q<small&&good;q++){const {A,B,cs,vals,p,qr}=pc[q],[P,Q,U]=vals[k][d+1];
     const x=((U+2*l*(f?Q:P)+(f?B:A)*l*l)%p+p)%p;
     const v=(1+(f?A:B)*x)%p*((1+cs[k]*x)%p)%p;
     if(!qr[v])good=false;
    }
    if(!good)continue;passing++;
    for(let q=small;q<primes.length&&good;q++){const p=primes[q],[A,B,C]=fixedResid(row,j,p),[P,Q]=qxy(row,mid+BigInt(d),p),U=((A?P*P:Q*Q)-1+p)%p*inv(A||B,p)%p;
     const x=((U+2*l*(f?Q:P)+(f?B:A)*l*l)%p+p)%p;
     if(!char[q][(1+(f?A:B)*x)%p*((1+C*x)%p)%p])good=false;
    }
    if(!good)continue;
    const hit={h,m,j:String(j),i:String(mid+BigInt(d)),fac:f,l};
    if(j< -2000n||j>2000n){unresolved.push(hit);continue}
    const x=exactShift(row,j,mid+BigInt(d),f,l);
    if(x&&x.control)known.push(hit);else if(x)more.push({...hit,...x});
   }
  }
 }
 return {hMax,mMax,radius,leash,parameters,curves,candidates,passing,known,more,unresolved}
}function directControls(){
 const checks=[];for(const [h,m]of [[3,0],[5,0],[3,1]]){const row=fixedHeightFamily(h,m);for(const k of [-1n,0n,1n]){const j=row.start+k*row.a;
 if(j< -1300n||j>1300n)continue;const src=concrete(row,j);if(!src)continue;const mid=(j>=0n?j/2n:(j-1n)/2n);
 for(const d of [-1n,0n,1n]){const i=mid+d;let [P,Q]=[1n,1n];for(let n=0n;n<(i<0n?-i:i);n++){
 const s=i<0n?-1n:1n;[P,Q]=[row.N*P+s*row.a*Q,row.N*Q+s*row.b*P];}
 for(const prime of [17,19,23,107,1999]){const p=BigInt(prime),nz=x=>Number(((x%p)+p)%p),[x,y]=qxy(row,i,prime);
 if(x!==nz(P)||y!==nz(Q)||fixedResid(row,j,prime)[2]!==Number(BigInt(src.abc[2])%p))throw Error('modular control');checks.push(1);}
 }}}return checks.length;
}
function originalFive(){
 const out=[];for(const [a,b,j,i,l]of [[1n,8n,4,2,1n],[5n,24n,-2,-1,3n]]){
 const N=isqrt(a*b+1n);function pq(i){let P=1n,Q=1n;const s=i<0?-1n:1n;
 for(let n=0;n<Math.abs(i);n++)[P,Q]=[N*P+s*a*Q,N*Q+s*b*P];return [P,Q];}
 const [P,Q]=pq(j),u=(P*P-1n)/a,w=N*u+P*Q,C=a+b+2n*(N+1n)*w, rootQ=pq(i)[1]+b*l,X=(rootQ*rootQ-1n)/b;
 const d=(1n+a*X)*(1n+b*X)*(1n+C*X),Y=isqrt(d);if(Y*Y!==d)throw Error('published example');
 out.push([a,b,C,X,Y].map(String));}return out;
}
function classify(results){return results.known.map(h=>{const row=fixedHeightFamily(h.h,h.m),i=BigInt(h.i),src=concrete(row,BigInt(h.j));let P=1n,Q=1n,sg=i<0n?-1n:1n;
 for(let n=0n;n<i*sg;n++)[P,Q]=[row.N*P+sg*row.a*Q,row.N*Q+sg*row.b*P];
 const D=h.fac?row.b/row.h:row.a/row.h,R=h.fac?Q:P,x=((R+BigInt(h.l)*D)**2n-1n)/D;
 return {...h,x:String(x),status:src.marks.includes(String(x))?'known':x<=0n?'nonpositive':'unclassified'};});}
const shifted=shiftScan(39,16,32,8);
console.log(JSON.stringify({controlComparisons:directControls(),published:originalFive(),smallHeights:scanHuge(51,24,64,8192),moving:shifted,survivors:classify(shifted)},null,2));
