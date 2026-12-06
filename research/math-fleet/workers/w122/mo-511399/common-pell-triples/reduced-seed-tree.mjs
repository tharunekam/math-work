import { createHash } from 'node:crypto';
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
function mZeroTree(limit,keepData=false){
 const H=BigInt(limit),rows=[],seen=new Set(),stats={bases:0,states:0,deepest:0,odd:0,even:0,duplicate:0},sgs=[1n,-1n];
 function grow(h,n,q,kind,depth){
 stats.states++;stats.deepest=Math.max(stats.deepest,depth);
 if(kind==='n'&&n>1n){if(h<=n||q*q!==4n*(h*h+1n)*(n*n-1n)+1n)throw Error('invalid seed');
 if(h%2n)stats.odd++;else stats.even++;
 const key=h+','+n;if(seen.has(key)){stats.duplicate++;return}seen.add(key);
 if(keepData||h<=6001n)rows.push([String(h),String(n),String(q)]);}
 for(const sign of sgs){
 let x=kind==='n'?n:h,y=q;const E=kind==='n'?2n*h*h+1n:2n*n*n-1n;
 const V=kind==='n'?h:n,W=kind==='n'?4n*h*(h*h+1n):4n*n*(n*n-1n);
 for(;;){
 [x,y]=[E*x+sign*V*y,E*y+sign*W*x];const X=x<0n?-x:x,Y=y<0n?-y:y;
 if(X>H)break;
 if(kind==='n'){if(X<=h)throw Error('descent n');grow(h,X,Y,'h',depth+1);}
 else{if(X<=n)throw Error('descent h');grow(X,n,Y,'n',depth+1);}
 }}}
 for(let h=1n;h**3n<=2n*H;h++){stats.bases++;grow(h,1n,1n,'n',0);}
 return {limit:String(H),...stats,rows};
}function searchTree(all,rad,cap){
 if(2*cap+1>30)throw Error('mask width');
 const ps=[];for(let p=17;p<2000;p++)if(!Array.from({length:Math.floor(Math.sqrt(p))-1},(_,i)=>i+2).some(q=>p%q===0))ps.push(p);
 const chars=ps.map(p=>{const a=new Uint8Array(p);for(let i=0;i<p;i++)a[i*i%p]=1;return a});
 const tabs=ps.map(()=>new Map),ng=2*rad+1,ni=2*cap+1,mask0=(1<<ni)-1;
 let seeds=0,models=0,positions=0,early=0,at40=0,final=0;const remaining=[];
 function pre(p,a,q){
 const B=4*(a*a+1)%p,N=(2*a*a+1)%p,D=(N*N-1+p)%p,ord=!D?2*p:(chars[q][D]?p-1:p+1);
 let t=1,s=0,iv=1;for(let n=1;n<p;n++){if(n*a%p===1){iv=n;break}}
 const c=new Uint16Array(ord);
 for(let i=0;i<ord;i++){const l=(t+(N+1)*s)%p,w=((N+1)*t+D*s)%p;
 c[i]=l*((a*(1+B)%p*l+2*w)%p)%p*iv%p;
 [t,s]=[(N*t+D*s)%p,(t+N*s)%p];}
 if(t!==1||s!==0)throw Error('norm unit period');return {N,B,c,ord,a,b:a*B%p};
 }
 for(const [hs,ns,qs]of all){
 const h=Number(hs);if(h%2===0)continue;seeds++;models+=ng;positions+=ng*ni;
 const n=Number(ns),q0=BigInt(qs),masks=new Int32Array(ng).fill(mask0);
 let left=ng*ni;
 for(let q=0;q<ps.length&&left;q++){
 const p=ps[q],a=h%p;if(!a)continue;let entry=tabs[q].get(a);
 if(!entry){entry=pre(p,a,q);if(q<40)tabs[q].set(a,entry);}
 const {N,b,c,ord}=entry, X=new Uint16Array(ni),qp=Number(q0%BigInt(p)),np=n%p;
 for(const sign of [-1,1]){let s=np,t=qp;for(let i=0;i<=cap;i++){X[cap+sign*i]=(s*s-1+p)%p;
 [s,t]=[((N*s+sign*a*t)%p+p)%p,((N*t+sign*b*s)%p+p)%p];}}
 const step=h%ord;let exponent=(((h-1)/2%ord-rad*step)%ord+ord)%ord;
 let next=0;
 for(let k=0;k<ng;k++){let z=masks[k],out=0,C=c[exponent];exponent=(exponent+step)%ord;
 while(z){const bit=z&-z;z^=bit;const xi=X[31-Math.clz32(bit)];if(chars[q][(1+C*xi)%p]){out|=bit;next++;}}
 masks[k]=out;}
 left=next;if(q===17)early+=left;if(q===39)at40+=left;
 }
 if(left){final+=left;for(let k=0;k<ng;k++){let z=masks[k];while(z){const bit=z&-z;z^=bit;remaining.push({h:hs,n:ns,q:qs,k:k-rad,i:31-Math.clz32(bit)-cap});}}}
 }
 return {rad,cap,seeds,models,positions,early,at40,final,remaining};
}function checkTreeResidues(rows){
 const primes=[17,31,47,79,127,211];let count=0;
 for(let k=0;k<rows.length;k+=Math.max(1,Math.floor(rows.length/64))){const [hs,ns,qs]=rows[k],h=BigInt(hs);if(h%2n===0n)continue;
 for(const pv of primes){const p=BigInt(pv);if(h%p===0n)continue;const a=h,b=4n*h*(h*h+1n),N=2n*h*h+1n,D=a*b;
 function mod(n){return (n%p+p)%p}function pair(n){let q=n<0n?-n:n,X=N%p,Y=1n,t=1n,s=0n;while(q){if(q%2n)[t,s]=[mod(t*X+D*s*Y),mod(t*Y+s*X)];q/=2n;if(q)[X,Y]=[mod(X*X+D*Y*Y),mod(2n*X*Y)]}return [t,n<0n?mod(-s):s]}
 let iv=1n;while(h*iv%p!==1n)iv++;
 const h0=Number(h%p),N0=Number(N%p),d0=Number(D%p),temp=new Uint8Array(pv);for(let i=0;i<pv;i++)temp[i*i%pv]=1;
 const ord=d0?(temp[d0]?pv-1:pv+1):2*pv,Cs=[];
 let T=1,S=0;for(let v=0;v<ord;v++){const l=(T+(N0+1)*S)%pv,w=((N0+1)*T+d0*S)%pv;
 Cs.push(Number((a+b)%p)*l%pv*l%pv*Number(iv)%pv+2*l*w%pv*Number(iv)%pv);
 [T,S]=[(N0*T+d0*S)%pv,(T+N0*S)%pv];}
 for(const w of [-16,0,16]){const j=(h-1n)/2n+BigInt(w)*h,[t,s]=pair(j),u=mod(s*(2n*t+(a+b)*s)),P=mod(t+a*s),Q=mod(t+b*s);
 const trueC=mod((a+b+2n*(N+1n)*(N*u+P*Q))*iv);if(Cs[Number((j%BigInt(ord)+BigInt(ord))%BigInt(ord))]%pv!==Number(trueC))throw Error('wrong coefficient period');
 for(const ix of [-8,0,8]){const [t,s]=pair(BigInt(ix)),P=mod(t*BigInt(ns)+a*s*BigInt(qs)),x=mod(P*P-1n);
 let r=Number(BigInt(ns)%p),v=Number(BigInt(qs)%p),sg=ix<0?-1:1;for(let e=0;e<Math.abs(ix);e++)[r,v]=[((N0*r+sg*h0*v)%pv+pv)%pv,((N0*v+sg*Number(b%p)*r)%pv+pv)%pv];
 if(Number(x)!==(r*r-1+pv)%pv)throw Error('wrong seed exponent');count++;}
 }}}
 return count;
}function fibonacciSources(rmax){
 const rows=[];let x=0n,y=1n;for(let i=0;i<=2*rmax;i++){if(i>=4&&i%2===0&&x%2n){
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
 const tmod=n=>Number((n%BigInt(ord)+BigInt(ord))%BigInt(ord)),j0=-BigInt(rad)*h-1n;
 const inv=(()=>{let k=1;while((a*k)%p!==1)k++;return k;})(),[t,s]=qpower(N,D,BigInt(tmod(j0)),p),[T,S]=qpower(N,D,BigInt(tmod(h)),p);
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
 for(let k=-rad;k<=rad;k++){if(!k)continue;models++;const j=BigInt(k)*h-1n,J=j>= -BigInt(cap+1)&&j<=BigInt(cap)?Number(j):cap+2;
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
 if(!ok)continue;const j=BigInt(k)*h-1n,hit={r:row.r,h:row.h,j:String(j),x};if(j< -1800n||j>1800n){unknown.push(hit);continue;}
 const src=fibConcrete(row,j);if(!src)throw Error('unexpected Fibonacci curve');const v=BigInt(x),F=src.abc.map(BigInt).reduce((s,a)=>s*(1n+a*v),1n);
 if(square(F)){if(src.marks.includes(String(x)))known++;else extra.push({...hit,...src,root:String(isqrt(F))});}
 }}
 }}
 return {rmax,rad,cap,seeds:rows.length,models,positions,survivors,known,extra,unknown};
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
}
const big=mZeroTree(10n**15n,true),odd=big.rows.filter(q=>BigInt(q[0])%2n!==0n),hashes=[];
for(let i=0;i<odd.length;i+=1024)hashes.push(createHash('sha256').update(JSON.stringify(odd.slice(i,i+1024)),'utf8').digest('hex'));
const low=odd.filter(q=>BigInt(q[0])<=6001n).map(q=>q[0]+','+q[1]).sort();
const direct=enumerateMZero(6001).rows.map(q=>q.h+','+q.p).sort();
if(JSON.stringify(low)!==JSON.stringify(direct))throw Error('independent reduced seeds');
const eligible=odd.filter(q=>(BigInt(q[1])**2n-1n)%BigInt(q[0])===0n);
const fib=fibonacciSources(60).filter(q=>BigInt(q.h)<=10n**15n).map(q=>q.h+','+q.n).sort();
if(JSON.stringify(fib)!==JSON.stringify(eligible.map(q=>q[0]+','+q[1]).sort()))throw Error('Fibonacci cross-check');
const ps=fibPrimes().slice(0,20),family=fibonacciSources(500);let distinct=0;
for(const q of family){const lists=ps.map(({p,qr})=>fibCharts(q,64,p,qr)),seen=new Set();for(let k=-64;k<=64;k++)if(k){const sig=lists.map(a=>a?a.cs[k+64]:'').join(',');if(seen.has(sig))throw Error('ambiguous models');seen.add(sig);distinct++;}}
const report={limit:big.limit,bases:big.bases,states:big.states,deepest:big.deepest,odd:big.odd,even:big.even,duplicate:big.duplicate,distinctOdd:new Set(odd.map(x=>x[0])).size,seedTriplesSHA256Per1024:hashes,lowOverlap:low.length,eligible,finite:searchTree(big.rows,16,8),residueControls:checkTreeResidues(big.rows),positiveRoots:fibOrbitScan(500,64,512),smallHeights:fibSmallBox(200,32,65536),distinctModels:distinct};
console.log(JSON.stringify(report,null,2));
