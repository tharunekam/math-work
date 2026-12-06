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
function qpower(N,d,n,p){let k=n<0n?-n:n,t=1,s=0,x=N%p,y=1;
 while(k){if(k%2n)[t,s]=[(t*x+d*s*y)%p,(t*y+s*x)%p];k/=2n;if(k)[x,y]=[(x*x+d*y*y)%p,2*x*y%p]}return [t,n<0n?(p-s)%p:s];
}
function fibPrimes(){
 const ps=[];for(let p=17;p<2000;p++)if(!Array.from({length:Math.floor(Math.sqrt(p))-1},(_,i)=>i+2).some(q=>p%q===0))ps.push(p);
 return ps.map(p=>{const qr=new Uint8Array(p);for(let i=0;i<p;i++)qr[i*i%p]=1;return {p,qr};});
}
function fixedIndexCatalog(J){
 const top=2*J+1,sp=new Int32Array(top+1),ps=[];for(let p=2;p<=top;p++)if(!sp[p]){ps.push(p);for(let i=p;i<=top;i+=p)if(!sp[i])sp[i]=p;}
 function divisors(n){if(!Number.isSafeInteger(n)||n<1)throw Error('divisor range');let ds=[1];for(const p of ps){if(p*p>n)break;let m=1;if(n%p)continue;const size=ds.length;while(n%p===0){n/=p;m*=p;for(let i=0;i<size;i++)ds.push(m*ds[i]);}}
 if(n>1)ds=ds.concat(ds.map(x=>x*n));return ds;}
 let indices=0,heightPositions=0,divisorPositions=0,universal=0,nontrivial=0,previous=0,low=0;const rows=[],groups=new Set;
 const qrPrimes=[11,13,17,19,23,29,31,37,41,43,47,53,59,61,67],qq=qrPrimes.map(p=>{const z=new Uint8Array(p);for(let x=0;x<p;x++)z[x*x%p]=1;return z;});
 for(let j=-J;j<=J;j++){if(j===0||j===-1)continue;indices++;const K=2*j+1;
 for(const h of divisors(Math.abs(K))){if(h===1)continue;heightPositions++;const L=K*K-1+K/h;if(L<=0)throw Error('nonpositive L');
 const ds=divisors(L),hh=BigInt(h),c=4n*hh**4n,d=4n*hh*hh+1n;
 for(const A of ds){if(!(A%2))continue;divisorPositions++;if(A===1){universal++;continue}
 let ok=true;for(let q=0;q<qrPrimes.length&&ok;q++){const p=qrPrimes[q],H=h%p,H2=H*H%p,zz=(4*(A%p)*(H2*H2%p)+4*H2+1)%p;if(!qq[q][zz])ok=false;}if(!ok)continue;
 const F=c*BigInt(A)+d,z=isqrt(F);if(z*z!==F)continue;nontrivial++;const base=1n+2n*hh*hh,ancien=(z-base)%c===0n,otherSign=(z+base)%c===0n;if(ancien)previous++;if(A<h*h)low++;
 groups.add(h+','+A);rows.push({h,A,j,z:String(z),previous:ancien,reflected:otherSign});
 }}}
 return {J,indices,heightPositions,divisorPositions,universal,nontrivial,previous,low,groups:groups.size,rows};
}function fixedIndexBox(rows,cap){
 const ps=fibPrimes(),early=32,tabs=ps.slice(0,early).map(({p,qr})=>Array.from({length:p},(_,a)=>{
 const z=new Int32Array(p),s=new Int32Array(p);let x=1;for(let w=0;w<p;w++)for(let bit=0;bit<32;bit++){x+=a;if(x>=p)x-=p;if(!x)z[w]|=1<<bit;else if(!qr[x])s[w]|=1<<bit;}return [s,z];}));
 const cache=ps.map(({p})=>{const invs=[0,1];for(let a=2;a<p;a++)invs[a]=(p-Math.floor(p/a)*invs[p%a]%p)%p;return invs;});
 function reduced(row,idx){const {p,qr}=ps[idx],h=row.h%p;if(!h)return null;const A=row.A%p,B=4*((h*h%p)*A+1)%p,N=(2*A*(h*h%p)+1)%p,d=(N*N-1+p)%p,order=d?(qr[d]?p-1:p+1):2*p;
 const [t,s]=qpower(N,d,BigInt((row.j%order+order)%order),p),l=(t+(N+1)*s)%p,w=((N+1)*t+d*s)%p;
 const C=(l*((h*(A+B)%p*l+2*w)%p)%p)*cache[idx][h]%p;return {p,A,B,C,qr};}
 let models=0,positions=0,preliminary=0,known=0,confirmed=0;const extra=[],unknown=[];
 for(const row of rows){models++;positions+=cap;
 const masks=ps.slice(0,early).flatMap((q,i)=>{const m=reduced(row,i);if(!m)return [];const {p,A,B,C}=m,[a,az]=tabs[i][A],[b,bz]=tabs[i][B],[c,cz]=tabs[i][C],arr=new Int32Array(p);
 for(let k=0;k<p;k++)arr[k]=~(a[k]^b[k]^c[k])|az[k]|bz[k]|cz[k];return [{p,arr}];});
 for(let w=0;w<Math.ceil(cap/32);w++){let mask=-1;for(const m of masks){mask&=m.arr[w%m.p];if(!mask)break;}
 while(mask){const bt=mask&-mask;mask^=bt;const x=w*32+32-Math.clz32(bt);if(x>cap)continue;preliminary++;
 if(x===row.h*row.h){known++;continue}
 let ok=true;for(let p=early;p<ps.length&&ok;p++){const m=reduced(row,p);if(!m)continue;const u=x%m.p;if(!m.qr[(1+m.A*u)%m.p*((1+m.B*u)%m.p)%m.p*((1+m.C*u)%m.p)%m.p])ok=false;}
 if(!ok)continue;confirmed++;
 const A=BigInt(row.A),h=BigInt(row.h),B=4n*(A*h*h+1n),N=2n*A*h*h+1n,a=h*A,b=h*B,j=BigInt(row.j),d=a*b;
 let e=j<0n?-j:j,t=1n,s=0n,T=N,S=1n;while(e){if(e%2n)[t,s]=[t*T+d*s*S,t*S+s*T];e/=2n;if(e)[T,S]=[T*T+d*S*S,2n*T*S];}if(j<0n)s=-s;
 const l=t+(N+1n)*s,W=(N+1n)*t+d*s,C=l*((a+b)*l+2n*W)/h,xx=BigInt(x),F=(1n+A*xx)*(1n+B*xx)*(1n+C*xx),y=isqrt(F);
 if(y*y!==F)continue;const P=t+a*s,Q=t+b*s,X=(P*P-1n)/A,Y=((N*P+a*Q)**2n-1n)/A,R=(C-A-B)/(A*B);
 const marks=[h*h,X,Y,R];if(marks.includes(xx)){known++;continue}extra.push({...row,x,abc:[A,B,C].map(String),marks:marks.map(String),root:String(y)});
 } }}
 return {cap,models,positions,preliminary,known,confirmed,extra,unknown};
}const pairList=[[0,1],[0,2],[0,3],[1,2],[1,3],[2,3]];
function rawDP(row,modulus){
 const h=BigInt(row.h),A=BigInt(row.A),a=h*A,b=4n*h*(h*h*A+1n),N=2n*h*h*A+1n,j=BigInt(row.j),D=a*b;let power=j<0n?-j:j,t=1n,s=0n;
 const nz=modulus?x=>((x%modulus)+modulus)%modulus:x=>x;
 let X=nz(N),Y=1n;while(power){if(power%2n)[t,s]=[nz(t*X+D*s*Y),nz(t*Y+s*X)];power/=2n;if(power)[X,Y]=[nz(X*X+D*Y*Y),nz(2n*X*Y)];}if(j<0n)s=nz(-s);
 const P=nz(t+a*s),Q=nz(t+b*s),U=nz(s*(2n*t+(a+b)*s)),V=nz((2n*N*N-1n)*U+(a+b)+2n*N*P*Q),W=nz(N*U+P*Q);
 return {abc:[nz(a),nz(b),U,V],roots:[nz(N),P,nz(N*P+a*Q),Q,nz(N*Q+b*P),W],a,b,N,h};
}
function normRows(row){
 const {a,b,h}=rawDP(row,1n),delta=(b-a)**2n-4n,ca=rawDP(row,a).abc,cb=rawDP(row,b).abc,cd=rawDP(row,delta).abc;
 const gcds=[h,gcd(a,ca[2]),gcd(a,ca[3]),gcd(b,cb[2]),gcd(b,cb[3]),gcd(delta,gcd(cd[2],cd[3]))];
 const result=[];
 for(let z=0;z<6;z++){const [u,v]=pairList[z],other=[0,1,2,3].filter(i=>i!==u&&i!==v),oi=pairList.findIndex(([a,b])=>a===other[0]&&b===other[1]),g0=gcds[oi],D=rawDP(row,g0),S=D.abc[u]+D.abc[v],w=D.roots[z];
 for(const sign of [-1,1]){const c=S+2n*BigInt(sign)*w;
 for(const [step,value]of [[1,c],[2,(4n*w*w-2n)*c+2n*S]]){
 const g=gcd(g0,value),fixed=[];for(const k of [u,v])if(k<2)fixed.push(g*(k?b:a));result.push({z,u,v,other,sign,step,g,fixed});}}}
 return result;
}
function transposedBox(rows,cap){
 const ps=fibPrimes(),ne=24,tabs=ps.slice(0,ne).map(({p,qr})=>Array.from({length:p},(_,a)=>{const m=new Int32Array(p),z=new Int32Array(p);let x=1;for(let w=0;w<p;w++)for(let i=0;i<32;i++){x+=a;if(x>=p)x-=p;if(!x)z[w]|=1<<i;else if(!qr[x])m[w]|=1<<i;}return [m,z];}));
 const cache=ps.map(({p})=>{const iv=[0,1];for(let a=2;a<p;a++)iv[a]=(p-Math.floor(p/a)*iv[p%a]%p)%p;return iv;});
 let charts=0,positions=0,preliminary=0,known=0,verified=0,invalid=0,notSeparated=0;
 const extra=[],dupes=[],pending=[];
 function residues(r,z){const {p}=ps[z],raw=rawDP(r,BigInt(p));return {p,roots:raw.roots.map(Number),ab:raw.abc.map(Number)};}
 function tri(raw,o,idx){const {p,roots,ab}=raw,gm=Number(o.g%BigInt(p));if(!gm)return null;const inv=cache[idx][gm],w=roots[o.z],s=(ab[o.u]+ab[o.v])%p;
 let c=(s+2*o.sign*w+2*p)%p;if(o.step===2)c=((4*w*w-2)*c+2*s+2*p)%p;
 return [ab[o.other[0]]*inv%p,ab[o.other[1]]*inv%p,c*inv%p];}
 for(let i=0;i<rows.length;i++){const r=rows[i],norm=normRows(r),full=[];
 const ini=ps.slice(0,ne).map((_,z)=>residues(r,z)),nx=Number(r.j);if(Math.abs(nx)<5)throw Error('source height lower bound');const low=rawDP({...r,j:nx>0?4:-4},null);if(low.abc[2]<=BigInt(cap)||low.abc[3]<=BigInt(cap))throw Error('source height too small');
 let ex=null;
 for(const o of norm){if(o.z===5&&o.sign===1&&o.step===1)continue;let sepA=false,sepB=false,sepC=false;const ms=[];
 for(let z=0;z<ne;z++){const tv=tri(ini[z],o,z);if(!tv)continue;const [a,b,c]=tv;sepA||=a!==b;sepB||=a!==c;sepC||=b!==c;const p=ps[z].p,ta=tabs[z][a],tb=tabs[z][b],tc=tabs[z][c],mask=new Int32Array(p);for(let w=0;w<p;w++)mask[w]=~(ta[0][w]^tb[0][w]^tc[0][w])|ta[1][w]|tb[1][w]|tc[1][w];ms.push({p,mask});}
 function exact(){ex??=rawDP(r,null);const w=ex.roots[o.z],s=ex.abc[o.u]+ex.abc[o.v],c1=s+2n*BigInt(o.sign)*w,C=o.step===1?c1:(4n*w*w-2n)*c1+2n*s;const abc=[ex.abc[o.other[0]],ex.abc[o.other[1]],C].map(v=>v/o.g);if(gcd(gcd(abc[0],abc[1]),abc[2])!==1n)throw Error('normalization');return {abc,source:[o.g*ex.abc[o.u],o.g*ex.abc[o.v]]};}
 if(!(sepA&&sepB&&sepC)){notSeparated++;if(Math.abs(nx)>3000){pending.push([r.h,r.A,r.j,o.z,o.sign,o.step]);continue}const e=exact();if(new Set(e.abc).size!==3||e.abc.some(v=>v<=0n)){invalid++;continue}}
 charts++;positions+=cap;const found=[];
 for(let w=0;w<Math.ceil(cap/32);w++){let mask=-1;for(const t of ms){mask&=t.mask[w%t.p];if(!mask)break}
 while(mask){const b=mask&-mask;mask^=b;const x=32*w+32-Math.clz32(b);if(x>cap)continue;preliminary++;if(o.fixed.some(v=>v===BigInt(x))){known++;continue;}
 let ok=true;for(let z=ne;z<ps.length&&ok;z++){const rv=full[z]??(full[z]=residues(r,z)),a=tri(rv,o,z);if(!a)continue;const p=rv.p,t=x%p;if(!ps[z].qr[(1+a[0]*t)%p*((1+a[1]*t)%p)%p*((1+a[2]*t)%p)%p])ok=false;}
 if(!ok)continue;verified++;found.push(x);
 }}
 if(found.length){const e=exact(),trueExtra=[];for(const v of found){const x=BigInt(v),F=e.abc.reduce((s,a)=>s*(1n+a*x),1n);if(square(F)&&!e.source.includes(x))trueExtra.push(v);}
 if(trueExtra.length)extra.push({src:[r.h,r.A,r.j],subset:[o.z,o.sign,o.step],g:String(o.g),digits:e.abc.map(a=>a.toString().length),marks:trueExtra});}
 }}
 return {cap,rows:rows.length,charts,positions,preliminary,known,verified,invalid,notSeparated,pending,extra};
}function findTransposeMarks(rows){
 const out=[];let charts=0,nregular=0,nfixed=0,three=0,four=0,five=0;const enriched=[];
 for(const row of rows){const ex=rawDP(row,null),opts=normRows(row);
 for(const o of opts){if(o.z===5&&o.sign===1&&o.step===1)continue;const [D,E]=o.other.map(k=>ex.abc[k]),S=ex.abc[o.u],T=ex.abc[o.v],w=ex.roots[o.z],c1=S+T+2n*BigInt(o.sign)*w,C=o.step===1?c1:(4n*w*w-2n)*c1+2n*(S+T),g=o.g;const abc=[D/g,E/g,C/g].sort((a,b)=>a<b?-1:1);if(abc[0]<=0n||new Set(abc).size!==3)continue;
 charts++;const marks=new Set([g*S,g*T]),details=[];const [a,b,c]=abc,num=c-a-b;
 if(num>0n&&num%a===0n&&(num/a)%b===0n){const x=num/a/b;if(!marks.has(x)){marks.add(x);nregular++;details.push(['regular',x.toString().length]);}}
 if(o.step===1){const complement=pairList.findIndex(([a,b])=>a===o.other[0]&&b===o.other[1]),M0=ex.roots[complement],M=M0<0n?-M0:M0,den=2n*(M+1n);
 for(const d of [D,E]){if(g*d%den)continue;const x=g*d/den;if(marks.has(x))continue;const F=(1n+a*x)*(1n+b*x)*(1n+c*x);if(square(F)){marks.add(x);nfixed++;details.push(['fixed',x.toString().length]);}}}
 if(marks.size>=3){three++;if(marks.size>=4)four++;if(marks.size>=5)five++;
 const small=abc[2].toString().length<=80;enriched.push({src:[row.h,row.A,row.j],sector:[o.z,o.sign,o.step],count:marks.size,extras:details,
 ...(small?{abc:abc.map(String),marks:[...marks].map(String)}:{})});}
 }}
 return {rows:rows.length,charts,nregular,nfixed,three,four,five,enriched};
}
const data=fixedIndexCatalog(50000),{rows,...catalog}=data,small=rows.filter(r=>Math.abs(r.j)<=1000);
const receipt={catalog,original:fixedIndexBox(rows,1048576),alternativeSmall:transposedBox(small,65536),alternativeLarge:transposedBox(rows,16384),specialMarks:findTransposeMarks(small)};
console.log(JSON.stringify(receipt,null,2));
