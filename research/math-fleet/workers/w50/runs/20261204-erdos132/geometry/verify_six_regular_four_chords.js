function smallRegularSix(maxN=15){
 const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a),out=[];
 for(let N=6;N<=maxN;N++){const seen=new Set(),list=[];function walk(S,x){if(S.length===6){if(S.reduce(gcd,N)!==1)return;let D=new Set();for(const [i,a] of S.entries())for(const b of S.slice(i+1)){let d=b-a;D.add(Math.min(d,N-d));}if(D.size>6)return;const key=S.join(',');if(seen.has(key))return;for(let u=1;u<N;u++)if(gcd(u,N)===1)for(const a of S)seen.add(S.map(b=>(u*(b-a+N))%N).sort((a,b)=>a-b).join(','));list.push({N,pins:S,q:D.size});return;}for(let i=x;i<=N-(6-S.length);i++)walk([...S,i],i+1);}walk([0],1);out.push(...list);}return out;
}
function sixRegularCalibrated(N){
 const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a),order=2*N,degree=Array.from({length:order},(_,i)=>i+1).filter(x=>gcd(x,order)===1).length,exp=48*degree+1,F=1n<<BigInt(exp);
 function power(a,j,p){let r=1n;for(;j;j>>=1n,a=a*a%p)if(j&1n)r=r*a%p;return r;}
 let odd=order;while(odd%2===0)odd/=2;let p,k,w,g;
 outer:for(k=BigInt(odd);k<F;k+=BigInt(2*odd)){p=k*F+1n;for(w=2n;w<=24n;w++)if(power(w,(p-1n)/2n,p)===p-1n){for(let b=2n;;b++){g=power(b,(p-1n)/BigInt(order),p);if(new Set(Array.from({length:order},(_,i)=>power(g,BigInt(i),p))).size===order)break;}break outer;}}
 if(!g||p<=4096n**BigInt(4*degree))throw Error("norm bound");const mod=x=>(x%p+p)%p,inverseCache=new Map(),inv=d=>{const x=mod(d);if(!inverseCache.has(x))inverseCache.set(x,power(x,p-2n,p));return inverseCache.get(x);},U=Array.from({length:order},(_,i)=>power(g,BigInt(i),p)),pack=(a,b)=>mod(a)+p*mod(b);
 const plus=(a,b)=>pack(a%p+b%p,a/p+b/p),minus=(a,b)=>pack(a%p-b%p,a/p-b/p),times=(a,b)=>pack(a%p*(b%p)+w*(a/p)*(b/p),a%p*(b/p)+(a/p)*(b%p)),dist=(a,b)=>times(minus(a[0],b[0]),minus(a[1],b[1])),roots=new Map();
 function root(d){if(roots.has(d))return roots.get(d);if(!d)return 0n;
 let v=d,ext=power(v,(p-1n)/2n,p)!==1n;if(ext)v=mod(v*inv(w));let t=power(v,k,p),a=power(v,(k+1n)/2n,p),c=power(w,k,p),m=exp;
 while(t!==1n){let i=1,z=t*t%p;while(z!==1n&&i<m){z=z*z%p;i++;}if(i>=m)throw Error('sqrt');let b=power(c,1n<<BigInt(m-i-1),p);a=a*b%p;c=b*b%p;t=t*c%p;m=i;}
 const r=ext?pack(0n,a):a;if(times(r,r)!==d)throw Error('square root');roots.set(d,r);return r;}
 const H=Array.from({length:N},(_,i)=>[U[2*i],U[(order-2*i)%order]]),key=v=>v.join(','),forbid=new Set(H.map(key));forbid.add('0,0');const oldFull=H.slice(1,(N>>1)+1).map(x=>dist(H[0],x));if(new Set(oldFull).size!==N>>1||oldFull.includes(0n))throw Error('host reduction collision');
 const pointCache=new Map();function grade(pins){
 const D=[];for(const [j,a] of pins.entries())for(const b of pins.slice(j+1)){const v=dist(H[a],H[b]);if(!D.includes(v))D.push(v);}const q=D.length,O=new Set(D),m=8-q,sites=new Map();
 const register=v=>{const id=key(v);if(forbid.has(id)||sites.has(id))return;const fresh=[...new Set(pins.map(i=>dist(v,H[i])).filter(x=>!O.has(x)))];if(fresh.length<=m)sites.set(id,{v,fresh});};
 for(let i=0;i<6;i++)for(let j=i+1;j<6;j++)for(let k=j+1;k<6;k++){const A=H[pins[i]],B=H[pins[j]],C=H[pins[k]],T=B[1]-A[1],E=B[0]-A[0],V=C[1]-A[1],W=C[0]-A[0],det=mod(T*W-E*V);if(!det)throw Error('triple');const h=inv(det);
 for(const R of D)for(const S of D)for(const Z of D){const a=R-S,b=R-Z,x=mod((a*W-b*E)*h),y=mod((T*b-V*a)*h);if(mod((x-A[0])*(y-A[1]))===R)register([x,y]);}}
 if(q<=4){for(const [i,a] of pins.entries())for(const b of pins.slice(i+1)){const d=dist(H[a],H[b]),I=inv(d);for(const R of D)for(const S of D){
 const sum=mod(d+R-S),s=root(mod(sum*sum-4n*d*R));for(const z of [s,minus(0n,s)]){const e=times(plus(sum,z),(p+1n)/2n),f=minus(sum,e),x=plus(H[a][0],times(times(minus(H[b][0],H[a][0]),e),I)),y=plus(H[a][1],times(times(minus(H[b][1],H[a][1]),f),I));if(dist([x,y],H[a])!==R||dist([x,y],H[b])!==S)throw Error("circle pair");register([x,y]);}}}}
 const axes=new Set();for(const [j,a] of pins.entries())for(const b of pins.slice(j+1))axes.add((a+b)%N);const free=[];
 for(const j of axes){if(new Set(pins.map(i=>{const n=(2*i-j+order)%order;return Math.min(n,order-n);})).size<=m)free.push(j);
 for(const i of pins)for(const R of D){const a=(2*i-j+order)%order,T=mod(U[a]+U[(order-a)%order]),s=root(mod(T*T-4n*(1n-R)));
 for(const z of [s,minus(0n,s)]){const t=times(plus(T,z),(p+1n)/2n);register([times(t,U[j]),times(t,U[(order-j)%order])]);}}}

 const calibrated=sites.size;
 if(q===4){
 const traces=new Map(),directions=[...new Set(free.flatMap(j=>[j,j+N]))];
 for(const j of directions)traces.set(j,[...new Set(pins.map(i=>{const a=(2*i-j+2*order)%order;return mod(U[a]+U[(order-a)%order]);}))]);
 const Z=(t,j)=>[times(t,U[j]),times(t,U[(order-j)%order])];
 const radiusSets=new Map(directions.map(j=>[j,new Set()]));
 const save=(j,t)=>{if(t!==0n&&t!==1n&&t!==p-1n)radiusSets.get(j).add(t);};
 for(const j of free)for(const l of free){const A=traces.get(j),B=traces.get(l);
 for(const a of A)for(const b of A)if(a!==b)for(const c of B)for(const d of B)if(c!==d){
 const num=mod(a-b),den=mod(c-d),diff=mod(den*den-num*num);if(!diff)continue;
 const t=mod((a*den*den-c*num*den)*inv(diff));save(j,t);}}
 const chords=new Set();for(const a of directions)for(const b of directions)if(a!==b)chords.add(dist([U[a],U[(order-a)%order]],[U[b],U[(order-b)%order]]));
 const tr=new Set([...traces.values()].flat()),all=new Set();
 for(const K of chords){for(const r of D){const a=root(mod(r*inv(K)));all.add(a);all.add(minus(0n,a));}
 for(const A of tr){const a=mod(K-1n);if(!a){if(A)all.add(inv(A));continue;}const b=root(mod(A*A+4n*a)),I=inv(2n*a);for(const k of [b,minus(0n,b)])all.add(times(plus(mod(-A),k),I));}}
 for(const j of directions)for(const r of all)save(j,r);
 for(const [j,R] of radiusSets)for(const t of R){const v=Z(t,j);if(pins.some(i=>O.has(dist(v,H[i]))))continue;register(v);}
 }

 const pts=[...sites.values()];let max=0,visits=0;
 function dfs(sel,V,colors){visits++;max=Math.max(max,sel.length);for(let j=0;j<V.length&&sel.length+V.length-j>max;j++){const a=V[j],ds=new Set([...colors,...a.fresh]);for(const b of sel){const d=dist(a.v,b.v);if(!O.has(d))ds.add(d);}if(ds.size<=m)dfs([...sel,a],V.slice(j+1),ds);}}
 dfs([],pts,[]);return {pins,q,free,calibrated,individual:pts.length,max,visits};
 }
 return {grade,cert:{N,degree,exp,p:String(p),k:String(k),w:String(w),g:String(g)}};
}
const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);const grouped=smallRegularSix().filter(v=>v.q===4);
const ids=process.argv.slice(2).length?process.argv.slice(2).map(Number):grouped.map((v,i)=>i);const fields=new Map();for(const i of ids){const z=grouped[i];if(!z)throw Error("unknown index");if(!fields.has(z.N))fields.set(z.N,sixRegularCalibrated(z.N));for(let u=1;u<=z.N/2;u++)if(gcd(u,z.N)===1){const r=fields.get(z.N).grade(z.pins.map(t=>t*u%z.N));console.log(JSON.stringify({i,u,...r}));}}
