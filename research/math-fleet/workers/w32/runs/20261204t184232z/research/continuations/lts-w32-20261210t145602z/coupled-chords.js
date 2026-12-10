function experiment(){
 const add=(a,b)=>[a[0]+b[0],a[1]+b[1]],sub=(a,b)=>[a[0]-b[0],a[1]-b[1]],mul=(a,b)=>[a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]],norm=a=>a[0]*a[0]+a[1]*a[1],mod=(a,p)=>(a%p+p)%p;
 const gcd=(a,b)=>b===0n?(a<0n?-a:a):gcd(b,a%b),check=(x,s)=>{if(!x)throw Error(s)};
 function pow(a,n,p){let x=1n;a=mod(a,p);while(n){if(n&1n)x=x*a%p;a=a*a%p;n>>=1n}return x}
 function prime(p){for(let d=2n;d*d<=p;d++)if(p%d===0n)return false;return p>=2n}
 function root(p){for(let i=2n;i<p;i++)if(pow(i,(p-1n)/2n,p)===p-1n)return pow(i,(p-1n)/4n,p);throw Error("no root")}
 function crt(rs,ps){let a=0n,m=1n;for(let j=0;j<ps.length;j++){let p=ps[j];a+=m*mod((rs[j]-a)*pow(m,p-2n,p),p);m*=p}return a>m/2n?a-m:a}
 const blocks=[5n,101n,1001n,10001n].map(x=>{let a=[];for(let p=x;a.length<4;p+=4n)if(prime(p))a.push(p);return a});
 function run(b,common){
 const ps=blocks.slice(0,b).flatMap(z=>common?z.slice(0,2):z),w=common?2:4,Q=ps.reduce((x,y)=>x*y,1n),io=ps.map(root);
 const factors=o=>Array.from({length:b},(_,j)=>{let z=crt(ps.map((p,k)=>k===w*j+o?mod(-pow(io[k],p-2n,p),p):k===w*j+o+1?pow(io[k],p-2n,p):0n),ps);return z%2n?z+Q:z});
 const T=factors(0),S=common?T:factors(2),t=2**b;
 const prods=ts=>Array.from({length:t},(_,h)=>ts.reduce((a,z,j)=>mul(a,[1n,(h>>j&1)?-z:z]),[1n,0n]));
 const H=prods(T),J=prods(S),A=[],type=[],witness=[],P=[];
 const code=(h,offset)=>Array.from({length:b},(_,j)=>(h>>j&1)*7**(j+offset)).reduce((x,y)=>x+y,0);
 for(let h=0;h<t;h++){const pin=A.length;A.push(mul(H[h],J[0]));type.push(0);const e=code(h,0);P.push([[e,1]]);let targets=[];for(let k=1;k<t;k++){targets.push(A.length);A.push(mul(H[h],sub(J[k],J[0])));type.push(1);P.push([[e+code(k,common?0:b),1],[e,-1]])}witness.push({pin,targets})}
 let keys=new Set(A.map(v=>v.join(",")));check(keys.size===A.length&&A.every(v=>!keys.has(v.map(x=>-x).join(","))),"disjoint");
 function signature(a,b){
  let z=a.concat(b),coeff=new Map();for(let i=0;i<z.length;i++)for(let j=i;j<z.length;j++){const e=Math.abs(z[i][0]-z[j][0]),c=z[i][1]*z[j][1]*(i!==j&&e===0?2:1);coeff.set(e,(coeff.get(e)||0)+c)}return [...coeff].filter(([,c])=>c!==0).sort((a,b)=>a[0]-b[0]).map(x=>x.join(":")).join(",");
 }
 const L=norm(mul(H[0],J[0])),cats=[new Set(),new Set(),new Set()],all=new Set(),sym=new Map(),rev=new Map();let G=0n,X=0n,maxFiber=0,edges=0,deficit=0,pin0=0,primeChecks=0,divPairs=0,unitPairs=0;
 const perPrime=ps.map(()=>0);
 for(let i=0;i<A.length;i++){let row=new Map();if(norm(A[i])>X)X=norm(A[i]);for(let j=0;j<A.length;j++){const v=add(A[i],A[j]),d=norm(v),s=signature(P[i],P[j]);check(d>0n,"zero");cats[type[i]+type[j]].add(d);all.add(d);row.set(d,(row.get(d)||0)+1);G=gcd(G,d);if(d===L)edges++;if(sym.has(s))check(sym.get(s)===d,"symbolic label inconsistency");else sym.set(s,d);if(rev.has(d))check(rev.get(d)===s,"accidental collision");else rev.set(d,s);
 let div=false;for(let q=0;q<ps.length;q++){const p=ps[q],l=mod(v[0]-io[q]*v[1],p),r=mod(v[0]+io[q]*v[1],p);check(mod(d,p)===mod(l*r,p),"split norm");primeChecks++;if(d%p===0n){div=true;perPrime[q]++}}if(div)divPairs++;else unitPairs++;
 }for(const f of row.values())maxFiber=Math.max(maxFiber,f);deficit+=A.length-row.size;if(i===0)pin0=row.size}
 for(const {pin,targets} of witness)for(const j of targets)check(norm(add(A[pin],A[j]))===L,"witness");
 if(common)check(pin0===t+1+t*(t-1)/2,"pin formula");
 return {b,common,ps,Q,T,S,L,stats:{n:A.length,K:all.size,cats:cats.map(s=>s.size),G,X,subperiod:X<Q*Q,maxFiber,edges,deficit,pin0,symbolicLabels:sym.size,primeChecks,divPairs,unitPairs,perPrime}};
 }
 return [1,2,3,4].flatMap(b=>[run(b,true),run(b,false)]);
}
console.log(JSON.stringify(experiment(),(_,v)=>typeof v==='bigint'?v.toString():v,2));
