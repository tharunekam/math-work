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
  else{const v=rootPrime(Number(D%P),p);if(v===null)return [];let x=BigInt(v),d=P,inv=invBig(2n*x%P,P);
   for(let j=1;j<k;j++){x+=d*modBig(((D-x*x)/d)*inv,P);d*=P;}local=[x,d-x];}
  const n=P**BigInt(k),iv=invBig(m%n,n),out=[];for(const u of roots)for(const v of local)out.push(u+m*modBig((v-u)*iv,n));roots=out;m*=n;if(!roots.length)break;}
 return roots;}
function normInputs(u,v,m,digits){
  const K=BigInt(m*u*v*(u+v)),U=BigInt(u),V=BigInt(v),M=BigInt(m),rhs=BigInt(2/(m*v)),d0=2*v*(u+v),k=2*u+v,fac=factors(d0),D=fac.reduce((z,[p,e])=>e%2?z*BigInt(p):z,1n),sq=sqrt(BigInt(d0)/D),BB=10n**BigInt(digits),max=K*BB-V,kB=BigInt(k),k2=kB*kB,div=[1],out=[];
  for(const [p,e]of factors(k)){const n=div.length;let q=1;for(let j=1;j<=e;j++){q*=p;for(let i=0;i<n;i++)div.push(q*div[i]);}}
  function offer(Z,W){if(Z<=0n||Z>max||W<0n||W%sq||Z*Z-D*W*W!==k2||(Z+V)%K)return;const b=(Z+V)/K,t=(U-V)*b-rhs;if(t<=0n||t%(U+V))return;const a=t/(U+V),R=M*U*U,H=M*V*(U+V)/2n,mi=M*V*V,c=a+b+a*b*R;
   for(const x of [mi,R,H]){const f=(1n+a*x)*(1n+b*x)*(1n+c*x);if(sqrt(f)**2n!==f)throw Error('invalid third');}
   out.push({u,v,m,abc:[a,b,c].map(String),marks:[mi,H,R].map(String)});
  }
  if(D===1n){let ds=[1n];for(const[p,e]of factors(k)){const n=ds.length;let q=1n;for(let j=1;j<=2*e;j++){q*=BigInt(p);for(let i=0;i<n;i++)ds.push(q*ds[i]);}}for(const lo of ds){const hi=k2/lo;if(hi<lo||(hi+lo)%2n)continue;offer((hi+lo)/2n,(hi-lo)/2n);}}
  else{const ir=sqrt(D),floor=(x,y)=>{let t=x/y;return x%y&&(x<0n)!==(y<0n)?t-1n:t;};
   for(const g0 of div){const g=BigInt(g0),h=k/g0,h2=BigInt(h)**2n;for(const root of exactRoots(D,h)){let P=-root,Q=h2,p0=0n,p1=1n,q0=1n,q1=0n;
    for(;;){const j=floor(P+ir+(Q<0n?1n:0n),Q),p=j*p1+p0,q=j*q1+q0,W=g*q;if(D*W*W>=max*max)break;const Z=g*(h2*p+root*q);
     if(Z>0n&&Z<=max&&Z*Z-D*W*W===k2)offer(Z,W);[p0,p1]=[p1,p];[q0,q1]=[q1,q];P=j*Q-P;Q=(D-P*P)/Q;}
   }}offer(kB,0n);}
  return [...new Map(out.map(r=>[r.abc[0],r])).values()].sort((a,b)=>BigInt(a.abc[0])<BigInt(b.abc[0])?-1:1);}
function fundamental(D){
 const a=sqrt(D);let P=0n,Q=1n,h0=0n,h1=1n,k0=1n,k1=0n;
 for(;;){const x=(a+P)/Q,h=x*h1+h0,k=x*k1+k0;if(h*h-D*k*k===1n)return [h,k];[h0,h1]=[h1,h];[k0,k1]=[k1,k];P=x*Q-P;Q=(D-P*P)/Q;}
}
function orbitSeeds(k,D,unit,rootsFunction=exactRoots){
 const [P,U]=unit,B=BigInt(k),norm=B*B,cap=B*P,ir=sqrt(D),div=[1],out=[[B,0n]];
 for(const [p,e]of factors(k)){const r=div.length;let t=1;for(let j=1;j<=e;j++){t*=p;for(let i=0;i<r;i++)div.push(t*div[i]);}}
 const floor=(x,y)=>{const z=x/y;return x%y!==0n&&(x<0n)!==(y<0n)?z-1n:z;};
 for(const g0 of div){const g=BigInt(g0),h=k/g0,mod=BigInt(h)**2n;for(const r of rootsFunction(D,h)){let p=-r,q=mod,s0=0n,s1=1n,t0=1n,t1=0n;
  for(;;){const a=floor(p+ir+(q<0n?1n:0n),q),s=a*s1+s0,t=a*t1+t0,W=g*t;if(D*W*W>=cap*cap)break;const z=g*(mod*s+r*t);if(z>=B&&z<cap&&W>0n&&z*z-D*W*W===norm)out.push([z,W]);[s0,s1]=[s1,s];[t0,t1]=[t1,t];p=a*q-p;q=(D-p*p)/q;}
 }}return [...new Map(out.map(pair=>[pair.join(','),pair])).values()];}
function quadraticProduct(x,y,D,m){return [(x[0]*y[0]+D*x[1]*y[1])%m,(x[0]*y[1]+x[1]*y[0])%m];}
function quadraticPower(x,j,D,m){let q=[1n,0n];while(j){if(j&1n)q=quadraticProduct(q,x,D,m);j>>=1n;if(j)x=quadraticProduct(x,x,D,m);}return q;}
export { sqrt, primes, factors, gcd, modBig, invBig, normInputs, fundamental, orbitSeeds, quadraticProduct, quadraticPower };
