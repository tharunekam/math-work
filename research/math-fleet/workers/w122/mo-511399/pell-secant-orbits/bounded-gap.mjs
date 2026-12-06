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
function rootsGeneral(D,fs){let m=1n,roots=[0n];for(const [p,k]of fs){if(!k)continue;const P=BigInt(p),abs=P**BigInt(k);let local;
 if(D%P===0n){if(k>1)return [];local=[0n];}
 else if(p===2){local=[1n];let n=2n;for(let j=1;j<k;j++){const m2=2n*n,ar=[];for(const t of local)for(const a of [t,t+n])if((a*a-D)%m2===0n)ar.push(a);local=ar;n=m2;}}
 else{const v=rootPrime(Number(D%P),p);if(v===null)return [];let r=BigInt(v),n=P,iv=invBig(2n*r%P,P);for(let j=1;j<k;j++){r+=n*modBig((D-r*r)/n*iv,P);n*=P;}local=[r,n-r];}
 const inv=invBig(m%abs,abs),ar=[];for(const r of roots)for(const t of local)ar.push(r+m*modBig((t-r)*inv,abs));m*=abs;roots=ar;if(!roots.length)break;
 }return roots;}
function closeSeeds(lo,hi){const found=[];let classes=0,progress=0,centers=0,modAccepted=0;
 const moduli=[64,63,65,11,13,17,19],qr=moduli.map(p=>{const z=new Uint8Array(p);for(let j=0;j<p;j++)z[j*j%p]=1;return z;});
 for(let hh=lo;hh<=hi;hh++){if(hh===1)continue;const H=BigInt(hh),k=H*H-1n,offset=2n*H,mMax=H**4n+2n*H*H+2n,fac=new Map;for(const u of [hh-1,hh+1])for(const [p,e] of factors(u))fac.set(p,e+(fac.get(p)||0));const fs=[...fac],all=[];
  function gc(i,g,res){if(i===fs.length){all.push([g,res]);return;}const [p,k]=fs[i];for(let e=0;e<=Math.floor(k/2);e++)gc(i+1,g*BigInt(p)**BigInt(e),[...res,[p,k-2*e]]);}
  gc(0,1n,[]);const divk=[];for(const[p,e]of fs){const base=divk.length?divk.splice(0):[1n];for(let j=0;j<=e;j++)for(const t of base)divk.push(t*BigInt(p)**BigInt(j));}
  const ds=[1n];for(const [p]of factors(2*hh)){const n=ds.length;for(let j=0;j<n;j++)ds.push(ds[j]*BigInt(p));}
  function accept(m,d){if(m<=H||m>mMax)return;centers++;const n=m*m-k,G=n*n+offset*offset;if(G%d)return;const q=G/d;if(moduli.some((p,i)=>!qr[i][Number(q%BigInt(p))]))return;modAccepted++;const t=sqrt(q);if(t*t===q){const u=m-H,v=m+H,F=(1n+u*u)*(1n+v*v)*(1n+u*v);if(sqrt(F)**2n!==F)throw Error("positive control");found.push([String(u),String(v)]);}}
  for(const d of ds){classes++;if(d===1n){for(const v of divk){const z=k/v;if(v>=z||(v+z)%2n)continue;accept((v+z)/2n,1n);}continue;}const ir=sqrt(d),maxSquare=mMax*mMax;
   for(const [g,res]of all){const N=k/(g*g);for(const r of rootsGeneral(d,res)){progress++;let P=-r,Q=N,p0=0n,p1=1n,q0=1n,q1=0n;
    for(;;){let z=(P+ir+(Q<0n?1n:0n)),a=z/Q;if(z%Q!==0n&&(z<0n)!==(Q<0n))a--;const p=a*p1+p0,q=a*q1+q0,V=q*g;if(d*V*V>=maxSquare)break;const m=g*(N*p+r*q);if(m>H&&m*m-d*V*V===k)accept(m,d);
     [p0,p1]=[p1,p];[q0,q1]=[q1,q];P=a*Q-P;Q=(d-P*P)/Q;}
   }}
  }
 }return {lo,hi,classes,progress,centers,modAccepted,found};}
const [lo,hi]=process.argv.slice(2).map(Number);console.log(JSON.stringify(closeSeeds(lo,hi)));
