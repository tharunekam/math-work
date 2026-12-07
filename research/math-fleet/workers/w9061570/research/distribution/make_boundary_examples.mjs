function gcd(a,b){while(b){const t=a%b;a=b;b=t;}return a<0n?-a:a;}
function powmod(a,n,m){let v=1n;for(;n;n>>=1n){if(n&1n)v=v*a%m;a=a*a%m;}return v;}
function inverse(a,m){
  let r=m,s=a%m,x=0n,y=1n;
  while(s){const q=r/s;[r,s]=[s,r-q*s];[x,y]=[y,x-q*y];}
  if(r!==1n)throw Error("nonunit");return (x%m+m)%m;
}
function sqrtFloor(n){
  let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));
  while(true){const y=(x+n/x)/2n;if(y>=x)return x;x=y;}
}
function largePowerThree(n){let f=1n,e=0;while(f*f<=2n*n){f*=3n;e++;}return [f,e];}
function primeCertificate(n,f,e){
  if((n-1n)%f||f*f<=n||f!==3n**BigInt(e))throw Error("Pocklington prerequisites");
  for(const a of [2n,3n,5n,7n,11n,13n,17n,19n,23n,29n,31n,37n]){
    if(powmod(a,n-1n,n)!==1n)return null;
    if(gcd(powmod(a,(n-1n)/3n,n)-1n,n)===1n)return {n:String(n),power_of_three:e,base:Number(a)};
  }
  return null;
}
function firstPrime(start,stop,residue,step,f,e){
  let n=start+(residue-start%step+step)%step;
  for(;n<stop;n+=step){const c=primeCertificate(n,f,e);if(c)return [n,c];}
  throw Error("no certified prime in interval");
}
export function makeExample(k){
  if(!Number.isInteger(k)||k<1||k>200)throw Error("unsupported digit length");
  const m=10n**BigInt(k);
  const seed=[];let product=1n,word="",width=1n;
  for(let p=3;;p+=2){
    let ok=p!==5;
    for(let i=2;ok&&i*i<=p;i++)if(p%i===0)ok=false;
    if(!ok)continue;
    seed.push(p);product*=BigInt(p);word+=String(p)+"1";
    width*=10n**BigInt(String(p).length+1);
    if(width>product*(10n**BigInt(2*k+14))&&word.length>k)break;
  }
  const leading=BigInt(word.slice(0,k));
  const vn=2n*m*product,vd=20n*(2n*leading+1n)*width;
  let decade=1n;while(decade*vn<2n*vd)decade*=10n;
  const p0=sqrtFloor(100n*decade*vd/vn);
  const [fp,ep]=largePowerThree(p0);
  const [p,pc]=firstPrime(p0,p0+p0/(100n*m),1n,2n*fp,fp,ep);
  const start=5n*10n**BigInt(4*k+22);
  const [fr,er]=largePowerThree(start),ur=inverse(product*p*p-10n,m);
  const j=((ur-1n)*inverse(fr,m)%m+m)%m;
  const [r,rc]=firstPrime(start,start+start/(100n*m),1n+fr*j,fr*m,fr,er);
  if(!(BigInt(seed.at(-1))<p&&p<r))throw Error("factor ordering");
  const N=String(product*p*p*r),C=word+String(p)+"2"+String(r)+"1";
  if(N.length!==C.length||N.slice(0,k)!==C.slice(0,k)||N.slice(-k)!==C.slice(-k))
    throw Error("decimal match");
  return {k,seed,p:pc,r:rc,n:N,code:C,digits:C.length,exactly_equal:N===C};
}

if(import.meta.url===new URL(process.argv[1], 'file:').href)
  console.log(JSON.stringify([1,3,6,12,25,50,100].map(makeExample),null,2));

export {firstPrime, largePowerThree, inverse};
