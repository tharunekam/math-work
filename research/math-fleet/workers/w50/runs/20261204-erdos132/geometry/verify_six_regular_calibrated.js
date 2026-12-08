function smallRegularSix(maxN=15){
 const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a),out=[];
 for(let N=6;N<=maxN;N++){const seen=new Set(),list=[];function walk(S,x){if(S.length===6){if(S.reduce(gcd,N)!==1)return;let D=new Set();for(const [i,a] of S.entries())for(const b of S.slice(i+1)){let d=b-a;D.add(Math.min(d,N-d));}if(D.size>6)return;const key=S.join(',');if(seen.has(key))return;for(let u=1;u<N;u++)if(gcd(u,N)===1)for(const a of S)seen.add(S.map(b=>(u*(b-a+N))%N).sort((a,b)=>a-b).join(','));list.push({N,pins:S,q:D.size});return;}for(let i=x;i<=N-(6-S.length);i++)walk([...S,i],i+1);}walk([0],1);out.push(...list);}return out;
}
function sixRegularCalibrated(N){
 const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a),order=2*N,degree=Array.from({length:order},(_,i)=>i+1).filter(x=>gcd(x,order)===1).length,exp=12*degree+1,F=1n<<BigInt(exp);
 function power(a,j,p){let r=1n;for(;j;j>>=1n,a=a*a%p)if(j&1n)r=r*a%p;return r;}
 let odd=order;while(odd%2===0)odd/=2;let p,k,w,g;
 outer:for(k=BigInt(odd);k<F;k+=BigInt(2*odd)){p=k*F+1n;for(w=2n;w<=24n;w++)if(power(w,(p-1n)/2n,p)===p-1n){for(let b=2n;;b++){g=power(b,(p-1n)/BigInt(order),p);if(new Set(Array.from({length:order},(_,i)=>power(g,BigInt(i),p))).size===order)break;}break outer;}}
 if(!g||p<=4096n**BigInt(degree))throw Error("norm bound");const mod=x=>(x%p+p)%p,inv=d=>power(mod(d),p-2n,p),U=Array.from({length:order},(_,i)=>power(g,BigInt(i),p)),pack=(a,b)=>mod(a)+p*mod(b);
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
 const axes=new Set();for(const [j,a] of pins.entries())for(const b of pins.slice(j+1))axes.add((a+b)%N);const free=[];
 for(const j of axes){if(new Set(pins.map(i=>{const n=(2*i-j+order)%order;return Math.min(n,order-n);})).size<=m)free.push(j);
 for(const i of pins)for(const R of D){const a=(2*i-j+order)%order,T=mod(U[a]+U[(order-a)%order]),s=root(mod(T*T-4n*(1n-R)));
 for(const z of [s,minus(0n,s)]){const t=times(plus(T,z),(p+1n)/2n);register([times(t,U[j]),times(t,U[(order-j)%order])]);}}}
 const pts=[...sites.values()];let max=0,visits=0;
 function dfs(sel,V,colors){visits++;max=Math.max(max,sel.length);for(let j=0;j<V.length&&sel.length+V.length-j>max;j++){const a=V[j],ds=new Set([...colors,...a.fresh]);for(const b of sel){const d=dist(a.v,b.v);if(!O.has(d))ds.add(d);}if(ds.size<=m)dfs([...sel,a],V.slice(j+1),ds);}}
 dfs([],pts,[]);return {pins,q,free,individual:pts.length,max,visits};
 }
 return {grade,cert:{N,degree,exp,p:String(p),k:String(k),w:String(w),g:String(g)}};
}
const assert=require('node:assert/strict'),gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a),fields=new Map(),results=[];for(const z of smallRegularSix().filter(z=>z.q>=5)){if(!fields.has(z.N))fields.set(z.N,sixRegularCalibrated(z.N));const h=fields.get(z.N),grades=[];for(let u=1;u<=z.N/2;u++)if(gcd(u,z.N)===1)grades.push(h.grade(z.pins.map(t=>u*t%z.N)));results.push({...z,grades});}for(const q of [5,6]){const s=results.filter(z=>z.q===q),g=s.flatMap(z=>z.grades);assert.equal(s.length,q===5?23:59);assert.equal(g.length,q===5?72:196);assert(g.every(v=>v.max<=(q===5?6:5)&&v.free.length<=(q===5?1:0)));}console.log(JSON.stringify({shapes:82,unitGrades:268,complete:true}));
