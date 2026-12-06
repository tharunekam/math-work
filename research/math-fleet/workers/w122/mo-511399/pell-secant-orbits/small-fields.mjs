function sqrt(n){if(n<2n)return n;let s=1n<<BigInt(Math.ceil(n.toString(2).length/2));for(;;){const z=(s+n/s)>>1n;if(z>=s)return s;s=z;}}
function primes(n){let a=new Uint8Array(n+1),p=[];for(let i=2;i<=n;i++)if(!a[i]){p.push(i);for(let j=i*i;j<=n;j+=i)a[j]=1;}return p;}
function factors(n){const out=[];for(let p=2;p*p<=n;p+=p===2?1:2)if(n%p===0){let q=1,e=0;while(n%p===0){q*=p;e++;n/=p;}out.push([p,e,q]);}if(n>1)out.push([n,1,n]);return out;}
function gcd(a,b){while(b){const t=a%b;a=b;b=t;}return a;}
function eg(a,m){let n=m,v=0,s=1;while(a){let q=Math.floor(n/a);[n,a]=[a,n-q*a];[v,s]=[s,v-q*s];}return n===1?(v%m+m)%m:null;}
function power(a,n,p){let r=1;for(;n;n=Math.floor(n/2)){if(n%2)r=r*a%p;a=a*a%p;}return r;}
const mod=(a,p)=>(a%p+p)%p;
function dualClassSearch(fieldCap,digits,minimum){
 const cap=10n**BigInt(digits),cache=new Map;let fields=0,steps=0; function negUnit(d){if(cache.has(d))return cache.get(d);fields++;const rt=Math.floor(Math.sqrt(d)),D=BigInt(d);let u=0,q=1,a=rt,P0=0n,P1=1n,Q0=1n,Q1=0n,unit=null,j=0;
  for(;;){const P=BigInt(a)*P1+P0,Q=BigInt(a)*Q1+Q0;steps++;if(P>cap)break;
   u=q*a-u;q=(d-u*u)/q;if(!Number.isInteger(q))throw Error("quadratic continued fraction");
   if(q===1&&u===rt){const norm=P*P-D*Q*Q;if(norm!==(j%2===0?-1n:1n))throw Error("period norm");if(norm===-1n)unit=P;break;}
   a=Math.floor((rt+u)/q);[P0,P1]=[P1,P];[Q0,Q1]=[Q1,Q];j++;}
  if(cache.size>35000)cache.clear();cache.set(d,unit);return unit;}

 const squarefree=Uint8Array.from({length:fieldCap+1},()=>1);for(const p of primes(Math.floor(Math.sqrt(fieldCap))))for(let i=p*p;i<=fieldCap;i+=p*p)squarefree[i]=0;
 const gr=[];let points=0,pairs=0,residue=0,classes=0,exact=0;const found=[];
 for(let d=2;d<=fieldCap;d++){if(!squarefree[d]||factors(d).some(([p])=>p%4===3))continue;const root=negUnit(d);if(root===null)continue;const D=BigInt(d),z=sqrt((root*root+1n)/D);if(D*z*z!==root*root+1n)throw Error("Pell start");const arr=[],A=2n*root*root+1n,B=2n*root*z;
  let x=root,y=z;while(x<=cap){arr.push([x,y]);[x,y]=[A*x+D*B*y,B*x+A*y];}gr.push({d,arr});points+=arr.length;}
 const mods=[64,63,65,11,13,17,19,23,29],qr=mods.map(m=>{const can=new Uint8Array(m);for(let v=0;v<m;v++)can[v*v%m]=1;return can;});
 for(let i=0;i<gr.length;i++){const {d:e,arr:us}=gr[i];for(let j=i;j<gr.length;j++){const {d:f,arr:vs}=gr[j],g=gcd(e,f),a=e/g,b=f/g,D=BigInt(a*b),us0=us.filter(([x,y])=>y%BigInt(b)===0n),vs0=vs.filter(([x,y])=>y%BigInt(a)===0n);if(!us0.length||!vs0.length)continue;classes++;const by=new Map;
  for(const [v]of vs0){const r=Number(v%D);if(!by.has(r))by.set(r,[]);by.get(r).push(v);}
  for(const [u]of us0){const list=by.get(Number(u%D))||[];for(const v of list){if(u===v||(i===j&&v<u)||u<=minimum||v<=minimum)continue;pairs++;const G=u*v+1n;if(G%D)throw Error("residue condition");const w=G/D;
   let yes=true;for(let k=0;k<mods.length;k++)if(!qr[k][Number(w%BigInt(mods[k]))]){yes=false;break;}if(!yes)continue;residue++;const q=sqrt(w);exact++;if(q*q===w){const Z=(1n+u*u)*(1n+v*v)*G;if(sqrt(Z)**2n!==Z)throw Error("false positive");found.push({u:String(u<v?u:v),v:String(u<v?v:u),e,f,d:a*b});}}
  }
 }}
 return {fieldCap,digits,minimum:String(minimum),negativeUnitFields:gr.length,points,pairClasses:classes,pairs,residue,exact,found};}
const [c,h,lo]=process.argv.slice(2);console.log(JSON.stringify(dualClassSearch(Number(c),Number(h),BigInt(lo))));
