import { readFileSync } from 'node:fs';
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
function crossQuadruples(aBound,uBound,radius){
 const models=new Map(),dupes=new Set();let pairs=0,quadruples=0,occurrences=0;
 for(let d=1;d<=aBound;d++)for(let r=2;r*r<=d*uBound+1;r++){
  const a=BigInt(d),rr=BigInt(r);
  if((r*r-1)%d)continue;const n=(r*r-1)/d;if(n<=d)continue;const u=BigInt(n);pairs++;
  for(const sign of [-1n,1n]){
   const R=rr*sign,B=a+u+2n*R,V=4n*R*(a+R)*(u+R);
   if(B<=0n||V<=0n)continue;
   const Q=[a,u,B,V].sort((x,y)=>x<y?-1:x>y?1:0);
   if(new Set(Q).size!==4)continue;
   const qkey=Q.join(',');if(dupes.has(qkey))continue;dupes.add(qkey);quadruples++;
   for(let i=0;i<4;i++)for(let j=i+1;j<4;j++){
    const U=Q[i],Y=Q[j],w=isqrt(U*Y+1n);
    if(w*w!==U*Y+1n)throw Error("D quadruple");
    const [D,E]=Q.filter((_,k)=>k!==i&&k!==j);
    for(const orientation of [-1n,1n]){
     let prev=0n,c=U+Y+orientation*2n*w;
     for(let k=1;k<=radius;k++){
      if(c>0n&&c!==D&&c!==E){
       const g=gcd(gcd(D,E),c),abc=[D/g,E/g,c/g].sort((x,y)=>x<y?-1:x>y?1:0);
       const key=abc.join(',');let row=models.get(key);
       if(!row){row={abc:abc.map(String),marks:new Set(),source:[...Q.map(String),i,j,Number(orientation),k]};models.set(key,row)}
       row.marks.add(String(g*U));row.marks.add(String(g*Y));occurrences++;
      }
      [prev,c]=[c,(4n*w*w-2n)*c-prev+2n*(U+Y)];
     }
    }
   }
  }
 }
 for(const obj of models.values()){
  const [a,b,c]=obj.abc.map(BigInt),R=c-a-b;if(R>0n&&R%(a*b)===0n)obj.marks.add(String(R/(a*b)));
  obj.marks=[...obj.marks];
 }
 return {aBound,uBound,radius,pairs,quadruples,occurrences,rows:[...models.values()]};
}function periodic(cap,rows){
  const pp=[17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163];
  const table=pp.map(p=>{
    const qr=new Uint8Array(p);for(let i=0;i<p;i++)qr[i*i%p]=1;
    return Array.from({length:p},(_,a)=>{
      const d=new Int32Array(p),z=new Int32Array(p);let v=1;
      for(let b=0;b<p;b++)for(let j=0;j<32;j++){
        v+=a;if(v>=p)v-=p;
        if(v===0)z[b]|=1<<j;else if(!qr[v])d[b]|=1<<j;
      }return [d,z];
    });
  });
  const result=[];let survivors=0;
  for(const row of rows){
    const [a,b,c]=row.abc.map(BigInt),known=new Set(row.marks.map(String));
    const masks=pp.map((p,i)=>{
      const t=table[i],A=t[Number(a%BigInt(p))],B=t[Number(b%BigInt(p))],C=t[Number(c%BigInt(p))];
      const arr=new Int32Array(p);for(let w=0;w<p;w++)arr[w]=~(A[0][w]^B[0][w]^C[0][w])|A[1][w]|B[1][w]|C[1][w];
      return arr;
    });
    const found=[];for(let block=0;block<Math.ceil(cap/32);block++){
      let mask=-1;for(let i=0;mask&&i<pp.length;i++)mask&=masks[i][block%pp[i]];
      while(mask){const bit=mask&-mask;mask^=bit;const xnum=1+block*32+31-Math.clz32(bit);if(xnum>cap)continue;
        const x=BigInt(xnum);survivors++;
        if(square((1n+a*x)*(1n+b*x)*(1n+c*x)))found.push(String(x));
      }
    }
    for(const m of known)if(BigInt(m)<=BigInt(cap)&&!found.includes(m))throw Error("positive control missing");
    result.push({abc:row.abc,known:[...known],within:found,extra:found.filter(x=>!known.has(x))});
  }
  return {cap,curves:rows.length,positions:cap*rows.length,survivors,result};
}
const project = (()=>{function sqrt(n){if(n<2n)return n;let s=1n<<BigInt(Math.ceil(n.toString(2).length/2));for(;;){const z=(s+n/s)>>1n;if(z>=s)return s;s=z;}}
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
function projectKernel(a0,b0,d,Xmax){
 const a=BigInt(a0),b=BigInt(b0),h=b-a,den=2n*a*b,off=a+b,Hmax=den*Xmax+off,sqMax=Hmax*Hmax,D0=factors(a0*b0).reduce((u,[p,e])=>e%2?u*BigInt(p):u,1n),ss=gcd(D0,d),D=D0*d/(ss*ss),marks=new Set;
 function add(H){if(H<=off||H>Hmax||(H-off)%den)return;const x=(H-off)/den,P=(1n+a*x)*(1n+b*x);if(P%d===0n&&sqrt(P/d)**2n===P/d)marks.add(x);}
 if(D===1n){const ds=[1n];for(const [p,e]of factors(b0-a0)){const n=ds.length;let t=1n;for(let j=1;j<=2*e;j++){t*=BigInt(p);for(let z=0;z<n;z++)ds.push(ds[z]*t);}}for(const u of ds){const v=h*h/u;if(v<u)continue;if((u+v)%2n===0n)add((u+v)/2n);}return [...marks];}
 const ir=sqrt(D),divs=[1];for(const [p,e] of factors(b0-a0)){const len=divs.length;let t=1;for(let i=1;i<=e;i++){t*=p;for(let j=0;j<len;j++)divs.push(t*divs[j]);}}
 const floor=(x,y)=>{const z=x/y;return x%y!==0n&&(x<0n)!==(y<0n)?z-1n:z;};
 for(const gi of divs){const g=BigInt(gi),h0=(b0-a0)/gi,m=BigInt(h0)**2n;for(const r of exactRoots(D,h0)){let P=-r,Q=m,p0=0n,p1=1n,q0=1n,q1=0n;
  for(;;){const j=floor(P+ir+(Q<0n?1n:0n),Q),p=j*p1+p0,q=j*q1+q0,V=g*q;if(D*V*V>=sqMax)break;const H=g*(m*p+r*q);if(H>off&&H*H-D*V*V===h*h)add(H);[p0,p1]=[p1,p];[q0,q1]=[q1,q];P=j*Q-P;Q=(D-P*P)/Q;}
 }}return [...marks].sort((a,b)=>a<b?-1:1);}
function gapFactors(x){let n=x,out=[];for(let p=2n;p<=1000000n&&p*p<=n;p+=p===2n?1n:2n){let e=0;while(n%p===0n){n/=p;e++}if(e)out.push([Number(p),e]);}if(n>1n){if(n>BigInt(Number.MAX_SAFE_INTEGER))throw Error('uncertified residual');out.push(...factors(Number(n)))}return out;}
function projectStrong(rows,primeLimit,kernelLimit,digits){
 const pp=primes(primeLimit),H=10n**BigInt(digits),L=BigInt(kernelLimit),cache=new Map,rich=[];let classes=0,eligible=0,candidates=0,curves=0,maxClasses=0;
 for(const row of rows){const [a0,b0,c0]=row.abc.map((x,i)=>i<2?Number(x):BigInt(x)),c=BigInt(c0),a=BigInt(a0),b=BigInt(b0),ps=[...new Set([...gapFactors(c-a),...gapFactors(c-b)].map(z=>z[0]))],Ds=[1n];for(const p of ps){const n=Ds.length,P=BigInt(p);for(let i=0;i<n;i++)Ds.push(Ds[i]*P);}
  const kerSeed=new Set(Ds.map(String));for(const t of row.seed||row.marks||[]){const x=BigInt(t);if(x<10000000n&&(1n+a*x)<1e12&&(1n+b*x)<1e12){let z=1n;const f=new Map;for(const v of [1n+a*x,1n+b*x])for(const [p,e]of factors(Number(v)))f.set(p,(f.get(p)||0)+e);for(const [p,e]of f)if(e%2)z*=BigInt(p);kerSeed.add(String(z));}}
  const dlist=[...kerSeed].map(BigInt),cp=pp.filter(p=>p>2&&c%BigInt(p)===0n),mods=[16,27,25,7,11,13,17,19,23],ok=mods.map(m=>{const squares=Array.from({length:m},(_,i)=>i*i%m);const cc=Number(c%BigInt(m));return Array.from({length:m},(_,d)=>{const s=new Set(squares.map(v=>d*v%m));for(let x=0;x<m;x++)if(s.has((1+cc*x)%m)&&s.has((1+a0*x)*(1+b0*x)%m))return true;return false;});});
  const ms=new Set((row.seed||row.marks||[]).map(String));for(const d of dlist){classes++;if(mods.some((m,i)=>!ok[i][Number(d%BigInt(m))])||cp.some(p=>power(Number(d%BigInt(p)),(p-1)/2,p)!==1))continue;eligible++;
   const key=a0+","+b0+","+d;let xs=cache.get(key);if(!xs){xs=projectKernel(a0,b0,d,H);if(cache.size>8000)cache.clear();cache.set(key,xs);}candidates+=xs.length;
   for(const x of xs){const F=1n+c*x;if(F%d===0n&&sqrt(F/d)**2n===F/d){const Z=F*(1n+a*x)*(1n+b*x);if(sqrt(Z)**2n!==Z)throw Error("false");ms.add(String(x));}}
  }
  curves++;maxClasses=Math.max(maxClasses,dlist.length);rich.push({abc:row.abc,marks:[...ms].sort((x,y)=>BigInt(x)<BigInt(y)?-1:1)});
 }return {digits,curves,classes,eligible,candidates,maxClasses,rich};}


return projectStrong;})();
const sectors=crossQuadruples(48,8000,2);
const scored=periodic(16384,sectors.rows).result;
const selected=scored.flatMap(q=>{const marks=[...new Set([...q.known,...q.extra])];return marks.length>=3?[{abc:q.abc,marks}]:[];});
const expected=JSON.parse(readFileSync(new URL('./deep-499.json',import.meta.url),'utf8'));
if(selected.length!==499 || expected.length!==499) throw Error('source coverage');
const byKey=new Map(expected.map(q=>[q[0].join(','),q]));
if(byKey.size!==499)throw Error('duplicate expected curve');
const allKeys=new Set(selected.map(q=>q.abc.join(',')));if(allKeys.size!==499||[...allKeys].some(k=>!byKey.has(k)))throw Error('unmatched curve');
const begin=Number(process.argv[2]||0),end=Number(process.argv[3]||499);
if(!Number.isSafeInteger(begin)||!Number.isSafeInteger(end)||begin<0||begin>end||end>499)throw Error('wrong interval');
let classes=0,eligible=0,candidates=0,extra=0;const partition={};
for(const q of selected.slice(begin,end)){
 const [a,b,c]=q.abc.map(BigInt),e=byKey.get(q.abc.join(','));
 const rr=project([{abc:q.abc,marks:[]}],400,1,500);
 if(rr.rich.length!==1||JSON.stringify(rr.rich[0].marks)!==JSON.stringify(e[1])||rr.classes!==e[2]||rr.eligible!==e[3]||rr.candidates!==e[4])throw Error('Pell / ledger disagreement on '+q.abc.join(','));
 for(const m of e[1]){const x=BigInt(m);if(x<=0n||x>10n**500n||!square((1n+a*x)*(1n+b*x)*(1n+c*x)))throw Error('invalid point');}
 for(const m of q.marks)if(!e[1].includes(m))throw Error('missing known input');
 classes+=rr.classes;eligible+=rr.eligible;candidates+=rr.candidates;extra+=e[1].filter(x=>!q.marks.includes(x)).length;
 partition[e[1].length]=(partition[e[1].length]||0)+1;
}
console.log(JSON.stringify({begin,end,classes,eligible,candidates,partition,extra},null,2));
