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
function lane(even){function fibonacciSources(rmax){
 const rows=[];let x=0n,y=1n;for(let i=0;i<=2*rmax;i++){if(i>=4&&i%2===0&&(even?x%2n===0n:x%2n===1n)){
 const n=y-x,h=x,q=2n*h*n-1n;if(h*h-h*n-n*n!==-1n||q*q!==1n+4n*(h*h+1n)*(n*n-1n))throw Error('Lucas invariant');
 rows.push({r:i/2,h:String(h),n:String(n),q:String(q)});} [x,y]=[y,x+y];}return rows;
}
function fibConcrete(row,j){
 const h=BigInt(row.h),n=BigInt(row.n),N=2n*h*h+1n,B=4n*(h*h+1n),q=2n*h*n-1n;
 let t=1n,s=0n,u=N,v=1n,e=j<0n?-j:j,D=h*h*B;
 while(e){if(e%2n)[t,s]=[t*u+D*s*v,t*v+s*u];e/=2n;if(e)[u,v]=[u*u+D*v*v,2n*u*v];}if(j<0n)s=-s;
 const P=t*n+h*s*q,Q=t*q+h*B*s*n,x=P*P-1n,z=(N*P+h*Q)**2n-1n,W=N*x+h*P*Q;
 if(W%(h*h))throw Error('nonintegral Fibonacci chart');const R=W/(h*h),C=1n+B+B*R,marks=[h*h,x,z,R];
 if(C<=B||new Set(marks).size!==4||marks.some(x=>x<=0n))return null;
 for(const m of marks)if(!square((1n+m)*(1n+B*m)*(1n+C*m)))throw Error('invalid Fibonacci mark');
 return {abc:['1',String(B),String(C)],marks:marks.map(String)};
}
function fibPrimes(){
 const ps=[];for(let p=17;p<2000;p++)if(!Array.from({length:Math.floor(Math.sqrt(p))-1},(_,i)=>i+2).some(q=>p%q===0))ps.push(p);
 return ps.map(p=>{const qr=new Uint8Array(p);for(let i=0;i<p;i++)qr[i*i%p]=1;return {p,qr};});
}
function fibCharts(row,rad,p,qr){
 const pp=BigInt(p),h=BigInt(row.h),a=Number(h%pp);if(!a)return null;
 const ns=Number(BigInt(row.n)%pp),qs=Number(BigInt(row.q)%pp),B=4*(a*a+1)%p,N=(2*a*a+1)%p,b=(a*B)%p,D=(N*N-1+p)%p,ord=D?(qr[D]?p-1:p+1):2*p;
 const tmod=n=>Number((n%BigInt(ord)+BigInt(ord))%BigInt(ord)),j0=-BigInt(rad)*(even?h/2n:h)-1n;
 const inv=(()=>{let k=1;while((a*k)%p!==1)k++;return k;})(),[t,s]=qpower(N,D,BigInt(tmod(j0)),p),[T,S]=qpower(N,D,BigInt(tmod(even?h/2n:h)),p);
 let P=(t*ns+a*s*qs)%p,Q=(t*qs+b*s*ns)%p;const cs=[];
 for(let k=-rad;k<=rad;k++){const X=(P*P-1+p)%p,W=(N*X+a*P*Q)%p;
 cs.push((1+B+(B*W%p)*inv%p*inv)%p);
 [P,Q]=[(T*P+a*S*Q)%p,(T*Q+b*S*P)%p];}
 return {N,a,b,B,D,cs,ns,qs};
}
function fibOrbitScan(rmax,rad,cap){
 const rows=fibonacciSources(rmax),ps=fibPrimes(),remaining=[],extras=[],known=[];let positions=0,models=0,initial=0,ordinary=0;
 for(const row of rows){const h=BigInt(row.h),cards=ps.slice(0,32).flatMap(({p,qr})=>{const card=fibCharts(row,rad,p,qr);if(!card)return [];
 const {N,a,b,ns,qs,cs}=card,vals=[];for(const which of [0,1]){const xs=new Uint16Array(2*cap+1),P0=which?ns:1,Q0=which?qs:1;
 for(const sg of [-1,1]){let P=P0,Q=Q0;for(let i=0;i<=cap;i++){xs[cap+sg*i]=(P*P-1+p)%p;[P,Q]=[((N*P+sg*a*Q)%p+p)%p,((N*Q+sg*b*P)%p+p)%p];}}vals.push(xs);}return [{p,qr,cs,vals}];});
 for(let k=-rad;k<=rad;k++){if(!k)continue;models++;const j=BigInt(k)*(even?h/2n:h)-1n,J=j>= -BigInt(cap+1)&&j<=BigInt(cap)?Number(j):cap+2;
 for(const f of [0,1])for(let i=-cap;i<=cap;i++){if(!f&&!i)continue;if(f&&(i===J||i===J+1)){ordinary++;continue}positions++;
 let ok=true;for(const c of cards)if(!c.qr[(1+c.cs[k+rad]*c.vals[f][cap+i])%c.p]){ok=false;break}
 if(!ok)continue;initial++;
 for(let q=32;q<ps.length&&ok;q++){const {p,qr}=ps[q];const x=fibCharts(row,rad,p,qr);if(!x)continue;const [t,s]=qpower(x.N,x.D,BigInt(i),p),P=(t*(f?x.ns:1)+x.a*s*(f?x.qs:1))%p;
 if(!qr[(1+x.cs[k+rad]*((P*P-1+p)%p))%p])ok=false;}
 if(!ok)continue;const hit={r:row.r,h:row.h,j:String(j),i,source:f};
 if(j< -1600n||j>1600n||i< -1600||i>1600){remaining.push(hit);continue}
 const src=fibConcrete(row,j);if(!src)throw Error('unexpected model');const B=BigInt(src.abc[1]),N=2n*h*h+1n;let P=f?BigInt(row.n):1n,Q=f?BigInt(row.q):1n,sg=i<0?-1n:1n;
 for(let z=0;z<Math.abs(i);z++)[P,Q]=[N*P+sg*h*Q,N*Q+sg*h*B*P];const xx=P*P-1n,V=1n+BigInt(src.abc[2])*xx;
 if(square(V)){if(src.marks.includes(String(xx)))known.push({...hit,x:String(xx)});else extras.push({...hit,...src,x:String(xx),root:String(P*Q*isqrt(V))});}
 }}}
 return {rmax,rad,cap,seeds:rows.length,models,positions,ordinary,initial,known,extras,remaining};
}function fibSmallBox(rmax,rad,cap){
 const ps=fibPrimes(),early=32,rows=fibonacciSources(rmax),extra=[],unknown=[];let models=0,positions=0,survivors=0,known=0;
 const tabs=ps.slice(0,early).map(({p,qr})=>Array.from({length:p},(_,a)=>{
 const s=new Int32Array(p),z=new Int32Array(p);let x=1;for(let t=0;t<p;t++)for(let i=0;i<32;i++){x+=a;if(x>=p)x-=p;if(!x)z[t]|=1<<i;else if(!qr[x])s[t]|=1<<i}return [s,z];}));
 for(const row of rows){const h=BigInt(row.h),cards=ps.slice(0,early).flatMap(({p,qr},q)=>{
 const cd=fibCharts(row,rad,p,qr);if(!cd)return [];const tb=tabs[q],A=tb[1],B=tb[cd.B],minus=new Int32Array(p),zeros=new Int32Array(p);
 for(let i=0;i<p;i++){minus[i]=A[0][i]^B[0][i];zeros[i]=A[1][i]|B[1][i];}
 return [{p,cs:cd.cs,tb,minus,zeros}];});
 for(let k=-rad;k<=rad;k++){if(!k)continue;models++;positions+=cap;
 const mm=cards.map(c=>{const arr=new Int32Array(c.p),[s,z]=c.tb[c.cs[k+rad]];for(let i=0;i<c.p;i++)arr[i]=~(c.minus[i]^s[i])|c.zeros[i]|z[i];return {p:c.p,arr};});
 for(let l=0;l<Math.ceil(cap/32);l++){
 let mask=-1;for(const q of mm){mask&=q.arr[l%q.p];if(!mask)break}while(mask){const bit=mask&-mask;mask^=bit;const x=32*l+32-Math.clz32(bit);if(x>cap)continue;survivors++;
 if(BigInt(x)===h*h){known++;continue}
 let ok=true;for(let q=early;q<ps.length&&ok;q++){const {p,qr}=ps[q],c=fibCharts(row,rad,p,qr);if(!c)continue;const t=x%p;if(!qr[(1+t)%p*((1+c.B*t)%p)%p*((1+c.cs[k+rad]*t)%p)%p])ok=false;}
 if(!ok)continue;const j=BigInt(k)*(even?h/2n:h)-1n,hit={r:row.r,h:row.h,j:String(j),x};if(j< -1800n||j>1800n){unknown.push(hit);continue;}
 const src=fibConcrete(row,j);if(!src)throw Error('unexpected Fibonacci curve');const v=BigInt(x),F=src.abc.map(BigInt).reduce((s,a)=>s*(1n+a*v),1n);
 if(square(F)){if(src.marks.includes(String(x)))known++;else extra.push({...hit,...src,root:String(isqrt(F))});}
 }}
 }}
 return {rmax,rad,cap,seeds:rows.length,models,positions,survivors,known,extra,unknown};
}function scanFibShifts(rmax,rad,span,smallL){
 const rows=fibonacciSources(rmax),ps=fibPrimes(),nfirst=28,known=[],extra=[],unknown=[];let models=0,candidates=0,initial=0;
 function mod(a,n){return (a%n+n)%n}function cinv(v,p){let k=1;while(k<p&&k*v%p!==1)k++;return k%p;}
 function candidateSets(h,n,q,B,N,fac,orig,par){const D=fac?B:1n,base=fac?(orig?q:1n)*(par?N:1n)%B:0n,out=new Set;
 if(!fac){for(let i=1;i<=smallL;i++)for(const e of [-1n,1n])out.add(String(e*BigInt(i)));for(const d of [n,h,h+n,h-n,2n*h])for(const e of [-1n,1n])out.add(String(e*d));}
 else{const roots=new Set;for(const a of [1n,N,q,mod(q*N,B)])for(const s of [-1n,1n])roots.add(String(mod(s*a,B)));
 for(const str of roots){const z=BigInt(str);if(z*z%B!==1n)throw Error('invalid CRT branch');let d=mod(z-base,B);if(2n*d>B)d-=B;
 for(let i=-2;i<=2;i++){const v=d+BigInt(i)*B;if(v)out.add(String(v));}}}
 return [...out].map(BigInt);
 }
 for(const row of rows){const h=BigInt(row.h),n=BigInt(row.n),q=BigInt(row.q),N=2n*h*h+1n,B=4n*(h*h+1n);
 const sets=[];for(let o=0;o<2;o++){sets[o]=[];for(let f=0;f<2;f++){sets[o][f]=[];for(let b=0;b<2;b++)sets[o][f][b]=candidateSets(h,n,q,B,N,f,o,b).map(v=>({v,sm:ps.slice(0,nfirst).map(({p})=>Number(mod(v,BigInt(p))))}));}}
 const cc=ps.slice(0,nfirst).map(({p,qr})=>{const v=fibCharts(row,rad,p,qr);if(!v)return null;return {...v,p,qr,invB:cinv(v.B,p),ord:v.D?(qr[v.D]?p-1:p+1):2*p};});
 for(let k=-rad;k<=rad;k++){if(!k)continue;models++;const j=BigInt(k)*(even?h/2n:h)-1n,mid=j>=0n?j/2n:(j-1n)/2n;
 for(let d=-span;d<=span;d++){const i=mid+BigInt(d),par=Number(mod(i,2n));
 const legs=cc.map(c=>{if(!c)return null;const [t,s]=qpower(c.N,c.D,mod(i,BigInt(c.ord)),c.p);return [[(t+c.a*s)%c.p,(t+c.b*s)%c.p],[(t*c.ns+c.a*s*c.qs)%c.p,(t*c.qs+c.b*s*c.ns)%c.p]];});
 for(let o=0;o<2;o++)for(let f=0;f<2;f++)for(const sh of sets[o][f][par]){candidates++;let ok=true;
 for(let z=0;z<nfirst&&ok;z++){const c=cc[z];if(!c||(f&&!c.B))continue;const p=c.p,root=(legs[z][o][f]+sh.sm[z])%p,x=((root*root-1+p)%p)*(f?c.invB:1)%p,other=f?1:c.B;
 if(!c.qr[(1+other*x)%p*((1+c.cs[k+rad]*x)%p)%p])ok=false;
 }if(!ok)continue;initial++;
 for(let z=nfirst;z<ps.length&&ok;z++){const {p,qr}=ps[z],c=fibCharts(row,rad,p,qr);if(!c||(f&&!c.B))continue;const ord=c.D?(qr[c.D]?p-1:p+1):2*p,[t,s]=qpower(c.N,c.D,mod(i,BigInt(ord)),p),base=f?(t*(o?c.qs:1)+c.b*s*(o?c.ns:1))%p:(t*(o?c.ns:1)+c.a*s*(o?c.qs:1))%p;
 const r=(base+Number(mod(sh.v,BigInt(p))))%p,x=((r*r-1+p)%p)*(f?cinv(c.B,p):1)%p,other=f?1:c.B;
 if(!qr[(1+other*x)%p*((1+c.cs[k+rad]*x)%p)%p])ok=false;
 }if(!ok)continue;
 const hit={r:row.r,h:row.h,j:String(j),i:String(i),seed:o,leg:f,shift:String(sh.v)};
 if(j< -1800n||j>1800n||i< -1800n||i>1800n){unknown.push(hit);continue;}const src=fibConcrete(row,j);
 let P=o?n:1n,Q=o?q:1n,sg=i<0n?-1n:1n;for(let step=0n;step<i*sg;step++)[P,Q]=[N*P+sg*h*Q,N*Q+sg*h*B*P];
 const rt=(f?Q:P)+sh.v,D=f?B:1n,x=(rt*rt-1n)/D;if((rt*rt-1n)%D!==0n)throw Error('nonintegral shift');if(x<=0n||src.marks.includes(String(x))){known.push({...hit,x:String(x)});continue}
 const F=(1n+x)*(1n+B*x)*(1n+BigInt(src.abc[2])*x),y=isqrt(F);if(y*y===F)extra.push({...hit,...src,x:String(x),root:String(y)});
 }}}}
 return {rmax,rad,span,smallL,seeds:rows.length,models,candidates,initial,known,extra,unknown};
}return {fibConcrete,scanFibShifts,fibSmallBox,fibOrbitScan};}
function sparseTree(limit){
 const H=BigInt(limit);
 function root(n,k){if(n<2n)return n;let x=1n<<BigInt(Math.ceil(n.toString(2).length/k));const X=BigInt(k);
 for(;;){const y=((X-1n)*x+n/x**(X-1n))/X;if(y>=x)return x;x=y;}}
 const PLUS=t=>4n*t*t*t+4n*t*t+4n*t+1n,MINUS=t=>4n*t*t*t-4n*t*t+4n*t-1n;
 function owner(h){const t=root(h/4n,3);for(const v of [t,t+1n]){if(v<1n)continue;
 if(PLUS(v)===h)return [v,1n];if(MINUS(v)===h)return [v,-1n];}return null;}
 function cutoff(fun){let t=root(H/4n,3);while(t&&fun(t)>H)t--;while(fun(t+1n)<=H)t++;return t;}
 const mainPlus=cutoff(PLUS),mainMinus=cutoff(MINUS),boundary=root(64n*H,5),byHeight=new Map,multis=[],first=[];
 let seen=0,odd=0,even=0,depthMax=0,primaryWitnesses=0,fullRowStates=0;
 function grow(h,n,q,kind,depth,base){fullRowStates++;depthMax=Math.max(depthMax,depth);
 if(kind==='n'&&n>1n){
 const primary=owner(h),isPrimary=primary&&n===2n*primary[0]**2n+primary[1]*primary[0]+1n;
 if(isPrimary){if(depth!==2||primary[0]!==base)throw Error('unexpected primary ancestry');primaryWitnesses++;}
 else{seen++;if(h%2n)odd++;else even++;if(primary)multis.push({h:String(h),n:String(n),against:'primary'});
 const old=byHeight.get(h);if(old!==undefined){if(old===n)throw Error('duplicate tree node');multis.push({h:String(h),n:String(n),against:String(old)});}
 else byHeight.set(h,n);if(first.length<20)first.push([String(h),String(n)]);}
 }
 for(const sg of [-1n,1n]){let x=kind==='n'?n:h,y=q;const E=kind==='n'?2n*h*h+1n:2n*n*n-1n,V=kind==='n'?h:n,W=kind==='n'?4n*h*(h*h+1n):4n*n*(n*n-1n);
 for(;;){[x,y]=[E*x+sg*V*y,E*y+sg*W*x];const X=x<0n?-x:x,Y=y<0n?-y:y;if(X>H)break;
 if(kind==='n'){if(X<=h)throw Error('ordering');const minH=X*Y-(2n*X*X-1n)*h;if(minH>H)break;grow(h,X,Y,'h',depth+1,base);}
 else{if(X<=n)throw Error('ordering');grow(X,n,Y,'n',depth+1,base);}
 }}}
 for(let h=1n;h<=boundary;h++)grow(h,1n,1n,'n',0,h);
 return {limit:String(H),primaryPlus:String(mainPlus),primaryMinus:String(mainMinus),maxOtherBase:String(boundary),enumeratedNonprimary:seen,nonprimaryOdd:odd,nonprimaryEven:even,primaryWitnesses,depthMax,fullRowStates,totalOdd:String(mainPlus+mainMinus+BigInt(odd)),totalEven:even,collisions:multis,first};
}function lucasParameterSearch(maxA,maxN){
 const ps=[];for(let n=5;n<=509;n++)if(!Array.from({length:Math.floor(Math.sqrt(n))-1},(_,i)=>i+2).some(q=>n%q===0))ps.push(n);
 const words=Math.ceil((maxN-1)/32),tables=ps.map(p=>{const qr=new Uint8Array(p);for(let i=0;i<p;i++)qr[i*i%p]=1;
 return Array.from({length:p},(_,a)=>{const ans=new Int32Array(words);let prev=0,t=1;
 for(let k=2;k<=maxN;k++){[prev,t]=[t,((a+2)*t-prev+p)%p];const u=t*t%p;if(qr[(4*a*(u*u%p)+4*u+1)%p])ans[(k-2)>>5]|=1<<((k-2)%32);}return ans;});});
 let coefficients=0,squareA=0,cases=0,modSurvivors=0,counts=[],actual=[];const positive={};
 for(let A=1;A<=maxA;A+=2){
 if(A>1&&Number.isInteger(Math.sqrt(A))){squareA++;continue;}
 coefficients++;cases+=maxN-1;let remaining=[];
 for(let w=0;w<words;w++){let mask=-1;for(let p=0;mask&&p<ps.length;p++)mask&=tables[p][A%ps[p]][w];
 while(mask){const bit=mask&-mask;mask^=bit;const n=2+32*w+31-Math.clz32(bit);if(n<=maxN)remaining.push(n);}}
 if(!remaining.length)continue;modSurvivors+=remaining.length;let prev=0n,h=1n,a=BigInt(A),ix=0;for(let k=2;k<=maxN&&ix<remaining.length;k++){[prev,h]=[h,(a+2n)*h-prev];if(k!==remaining[ix])continue;ix++;
 const v=4n*a*h**4n+4n*h*h+1n,z=isqrt(v);if(z*z===v){if(A===1)positive[k]=true;else actual.push({A,k,h:String(h),u:String(prev),z:String(z)});}}
 if(A!==1)counts.push([A,remaining.length]);
 }
 return {maxA,maxN,primeCount:ps.length,coefficients,skippedSquareA:squareA,cases,modSurvivors,ancestral:Object.keys(positive).length,nonancestral:actual,extraSurvivors:counts};
}const odd=lane(false),even=lane(true);
const receipt={compressed15:sparseTree(10n**15n),compressed24:sparseTree(10n**24n),lucas:lucasParameterSearch(1000001,600),oddShifts:odd.scanFibShifts(500,64,2,12),evenOrbits:even.fibOrbitScan(500,64,512),evenBox:even.fibSmallBox(200,32,65536),evenShifts:even.scanFibShifts(500,64,2,12),firstEven:even.fibConcrete({h:'8',n:'5'},3n)};
console.log(JSON.stringify(receipt,null,2));
