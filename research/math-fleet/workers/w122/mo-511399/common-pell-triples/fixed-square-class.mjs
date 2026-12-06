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
function fixedSquareClass(H){
 const primes=new Uint8Array(H+1),mPart=new Uint32Array(H+1);mPart.fill(1);const counts={H,heights:0,nontrivialSquarePart:0,positions:0,candidates:0,hits:0,largestSquarePart:0};const hits=[];
 function pow(a,e,p){let t=1;while(e){if(e%2)t=t*a%p;a=a*a%p;e=Math.floor(e/2);}return t;}
 for(let p=2;p<=H;p++){if(primes[p])continue;for(let z=p*p;z<=H;z+=p)primes[z]=1;if(p%4!==1)continue;
 let u=2;while(pow(u,(p-1)/2,p)===1)u++;const r=pow(u,(p-1)/4,p),neg=p-r,inv=(neg+(neg%2?p:0))/2;
 const correction=(p-((r*r+1)/p%p)*inv%p)%p,modulus=p*p,R=r+p*correction;
 if((r*r+1)%p!==0||!Number.isSafeInteger(modulus))throw Error('lift range');
 for(const root of [R,modulus-R])for(let h=root;h<=H;h+=modulus){const Q=h*h+1;if(Q%modulus)throw Error('wrong lifted root');
 let e=0,q=Q;while(q%p===0){q/=p;e++;}mPart[h]*=p**Math.floor(e/2);}}

 const small=[3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179],qr=small.map(p=>{const r=new Uint8Array(p);for(let i=0;i<p;i++)r[i*i%p]=1;return r;});
 for(let h=1;h<=H;h++){counts.heights++;const m=mPart[h];counts.largestSquarePart=Math.max(counts.largestSquarePart,m);if(m<=2)continue;counts.nontrivialSquarePart++;
 const Q=h*h+1,d=Q/(m*m),B=4*Q;if(!Number.isSafeInteger(d))throw Error('class');if(2*(d-1)>=m)continue;
 for(let x=d===1?1:d-1;2*x<m;x+=d){counts.positions++;let ok=true;for(let z=0;z<small.length&&ok;z++){const p=small[z],j=x%p;ok=qr[z][((d%p)*((1+j)%p)%p)*((1+B%p*j)%p)%p];}if(!ok)continue;counts.candidates++;const val=BigInt(d)*(1n+BigInt(x))*(1n+BigInt(B)*BigInt(x));if(square(val)){counts.hits++;hits.push({h,m,d,x});}}}
 return {counts,hits};}function gcdSmall(a,b){while(b){const r=a%b;a=b;b=r;}return a;}
function siftPairX(limit,M,primeCap,inputs=null){
 const prime=[],sp=new Uint32Array(Math.max(limit+2,primeCap+1));for(let p=2;p<sp.length;p++)if(!sp[p]){if(p<=primeCap)prime.push(p);for(let i=p;i<sp.length;i+=p)if(!sp[i])sp[i]=p;}
 const allowed=[];for(let i=1;i<M;i+=4){let ok=true;for(let f of [3,7,11,19,23,31,43,47])if(M%f===0&&i%f===0)ok=false;if(ok)allowed.push(i);}
 const controls=[],remaining=[],counts={tested:0,elementary:0,modular:0,squareInputs:0},tabs=prime.filter(p=>p>2).map(p=>{const qr=new Uint8Array(p);for(let t=0;t<p;t++)qr[t*t%p]=1;return {p,qr,cache:new Map};});
 function card(x,t){const {p,qr,cache}=t,Z=x%p;let res=cache.get(Z);if(res!==undefined)return res;const s=(2*Z+1)%p,D=(s*s-1+p)%p;
 const candidate=D?(qr[D]?p-1:p+1):p;if((2*M)%candidate&&D)return null;if(!D&&M%p)return null;
 let U=0,V=1,R=[];do{R.push(qr[((1+Z)*(U*U%p)%p+p-1)%p]);const a=(2*s*V-U+p)%p;U=V;V=a;}while(U!==0||(V!==1&&V!==p-1));
 if(M%R.length){cache.set(Z,false);return false;}const tab=Uint8Array.from(R);cache.set(Z,tab);return tab;}
 const end=inputs?inputs.length:limit;
 for(let i=0;i<end;i++){const x=inputs?inputs[i]:i+1;counts.tested++;let a=x+1,eligible=[0,1,4].includes(x%8)&&(a%4!==0);if(Math.floor(Math.sqrt(x))**2===x){counts.squareInputs++;continue;}
 if(eligible)while(a>1){const p=sp[a];if(p%4===3){eligible=false;break}while(a%p===0)a/=p;}
 if(!eligible){counts.elementary++;continue;}
 let live=allowed;for(const t of tabs){if(!live.length)break;const tb=card(x,t);if(tb)live=live.filter(n=>tb[n%tb.length]);}
 if(!live.length)counts.modular++;else remaining.push([x,live.length,live.slice(0,12)]);
 }return {limit,M,primeCap,counts,remaining};}function auditSplit(H,Xmax){const stats={H,Xmax,pairs:0,hits:0,exceptions:0,controls:0,allRecurrenceTerms:0};
function sf(a){let d=1n;for(let p=2n;p*p<=a;p++){let e=0;while(a%p===0n){a/=p;e++;}if(e%2)d*=p;}return a*d;}
for(let Q=1;Q<=H;Q++){const q=BigInt(Q),d=sf(q),m=isqrt(q/d),pred=new Set();
 for(let x=1;x<=Xmax&&x<Q;x++){let lo=0n,hi=1n;const z=2n*BigInt(x)+1n;while(BigInt(x+1)*hi*hi<=q){stats.allRecurrenceTerms++;if(BigInt(x+1)*hi*hi===q)pred.add(x);[lo,hi]=[hi,2n*z*hi-lo];}}
 for(let x=1;x<=Xmax;x++){stats.pairs++;const X=BigInt(x),v=(1n+X)*(1n+4n*q*X);const yes=v%d===0n&&square(v/d);if(yes!==pred.has(x))throw Error('recurrent characterization Q='+Q+' x='+x);if(!yes)continue;stats.hits++;if(x===Q-1)stats.controls++;else{if(2n*X>=m)throw Error('size');stats.exceptions++;}}}return stats;}
const raw=auditSplit(1200,100),heightEnumeration=fixedSquareClass(10000000),inputEnumeration=siftPairX(10000000,5040,2500);
const remainingEnumeration=siftPairX(10000000,55440,5000,inputEnumeration.remaining.map(row=>row[0]));
if(remainingEnumeration.remaining.length||heightEnumeration.hits.length)throw Error('remaining split class');
const x=10000001n,z=2n*x+1n,U=16n*z**4n-12n*z*z+1n,firstPossibleH=String(isqrt((x+1n)*U*U-1n)+1n);
console.log(JSON.stringify({raw,heightEnumeration,inputEnumeration,remainingEnumeration,firstPossibleH},null,2));
