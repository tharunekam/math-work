function sqrt(n){if(n<2n)return n;let s=1n<<BigInt(Math.ceil(n.toString(2).length/2));for(;;){const z=(s+n/s)>>1n;if(z>=s)return s;s=z;}}
function primes(n){let a=new Uint8Array(n+1),p=[];for(let i=2;i<=n;i++)if(!a[i]){p.push(i);for(let j=i*i;j<=n;j+=i)a[j]=1;}return p;}
function factors(n){const out=[];for(let p=2;p*p<=n;p+=p===2?1:2)if(n%p===0){let q=1,e=0;while(n%p===0){q*=p;e++;n/=p;}out.push([p,e,q]);}if(n>1)out.push([n,1,n]);return out;}
function gcd(a,b){while(b){const t=a%b;a=b;b=t;}return a;}
function eg(a,m){let n=m,v=0,s=1;while(a){let q=Math.floor(n/a);[n,a]=[a,n-q*a];[v,s]=[s,v-q*s];}return n===1?(v%m+m)%m:null;}
function power(a,n,p){let r=1;for(;n;n=Math.floor(n/2)){if(n%2)r=r*a%p;a=a*a%p;}return r;}
const mod=(a,p)=>(a%p+p)%p;

function seriesFor(a,b,mMax,cMax){
  const series=[];
  for(let x=1;x<=mMax;x++){
    const m=x;let d=1,u=1;const f=new Map;
    for(const v of [1+a*x,1+b*x])for(const[p,e]of factors(v))f.set(p,e+(f.get(p)||0));
    for(const[p,e]of f){if(e%2)d*=p;u*=p**Math.floor(e/2);}
    let roots=[0],modulus=1;
    for(const [p,e,q] of factors(x)){
      const local=q===2?[1]:p===2&&e>=3?[1,q-1,q/2-1,q/2+1]:[1,q-1];
      const inv=eg(modulus%q,q),next=[];
      for(const t of roots)for(const r of local)next.push(t+modulus*(mod(r-t,q)*inv%q));
      roots=next;modulus*=q;
    }
    for(const z of roots){
      const r=u*z%x,c0=Number((BigInt(d)*BigInt(r)*BigInt(r)-1n)/BigInt(x));
      if(c0<=cMax)series.push({m,x,d,r,c0});
    }
  }
  return series;
}
function squareRows(a,b,mMax,cMax){
  const series=seriesFor(a,b,mMax,cMax),rows=[];let incidences=0;
  for(let h=0;h*h<=cMax;h+=25000){
    const lo=Math.max(b+1,h*h),hi=Math.min(cMax,(h+25000)**2-1),seen=new Map,multi=new Map;
    for(const {x,d,r,c0} of series){if(c0>hi)continue;
      let j=Math.max(0,Math.ceil((Math.sqrt((lo*x+1)/d)-r)/x)),s=r+j*x,c=c0+d*j*(2*r+x*j);
      while(j&&c-d*(2*s-x)>=lo){c-=d*(2*s-x);s-=x;j--;}
      while(c<lo){c+=d*(2*s+x);s+=x;}
      while(c<=hi){incidences++;const old=seen.get(c);if(old===undefined)seen.set(c,x);else{if(!multi.has(c))multi.set(c,[old]);multi.get(c).push(x);}
        c+=d*(2*s+x);s+=x;if(!Number.isSafeInteger(c))throw Error("integer range");
      }
    }
    for(const [c,marks] of multi){for(const z of marks){const x=BigInt(z),F=(1n+BigInt(a)*x)*(1n+BigInt(b)*x)*(1n+BigInt(c)*x);if(sqrt(F)**2n!==F)throw Error("root");}rows.push({a,b,c:String(c),marks});}
  }
  return {incidences,rows};
}
function positiveInputs(abc,seed,height){
  const co=abc.map(BigInt),[A,B,C]=co,marks=new Set(seed.map(String));
  if((C-A-B)%(A*B)===0n&&(C-A-B)/(A*B)>0n)marks.add(String((C-A-B)/(A*B)));
  const filters=[];
  for(const p of primes(173).filter(p=>p>=5)){
    const abc=co.map(v=>Number(v%BigInt(p))),sq=new Uint8Array(p);for(let j=0;j<p;j++)sq[j*j%p]=1;
    const ok=Array.from({length:p},(_,j)=>sq[abc.reduce((s,a)=>s*(1+a*j)%p,1)]),sum=ok.reduce((s,v)=>s+v,0);if(sum===p)continue;
    const words=new Uint32Array(p);let w=0;for(let j=0;j<32;j++)w|=ok[j%p]<<j;
    for(let j=0;j<p;j++){words[j]=w;w=(w>>>1)|(ok[(j+32)%p]<<31);}filters.push({p,sum,words});
  }
  filters.sort((a,b)=>a.sum*b.p-b.sum*a.p);
  const size=Math.floor(height/32)+1,live=Uint32Array.from({length:size},(_,i)=>i),words=new Uint32Array(size).fill(0xffffffff);let n=size;
  for(const f of filters){let k=0;for(let j=0;j<n;j++){const i=live[j],w=words[i]&f.words[32*i%f.p];if(w){words[i]=w;live[k++]=i;}}n=k;if(!n)break;}
  const prod=x=>co.reduce((s,a)=>s*(1n+a*x),1n);
  for(let j=0;j<n;j++){const i=live[j];let w=words[i];while(w){const bit=w&-w,t=32*i+31-Math.clz32(bit);w^=bit;if(t<1||t>height)continue;const F=prod(BigInt(t));if(sqrt(F)**2n===F)marks.add(String(t));}}
  for(const t of marks){const F=prod(BigInt(t));if(sqrt(F)**2n!==F)throw Error("false input");}
  return [...marks].sort((a,b)=>BigInt(a)<BigInt(b)?-1:1);
}
const rootTables=new Map();
function generalProjection(A,B,C,height){
 const a=BigInt(A),b=BigInt(B),c=BigInt(C),h=b-a,ab=a*b,offset=a+b,den=2n*ab,Hmax=den*height+offset;
 const ps=[...new Set([...factors(Number(C)-A),...factors(Number(C)-B)].map(z=>z[0]))];
 const cp=factors(Number(C)).map(z=>z[0]).filter(p=>p>2&&p<1000000);
 const small=[16,27,25,7,11,13,17,19,23],valid=small.map(p=>{const m=Number(c%BigInt(p)),s=Array.from({length:p},(_,j)=>j*j%p);
   return Array.from({length:p},(_,d)=>{const r=new Set(s.map(v=>d*v%p));for(let x=0;x<p;x++)if(r.has((1+m*x)%p)&&r.has((1+A*x)*(1+B*x)%p))return true;return false;});});
 const base=factors(A*B).reduce((u,[p,e])=>e%2?u*BigInt(p):u,1n),gs=[];for(let g=1;g<=B-A;g++)if((B-A)%g===0)gs.push(BigInt(g));
 let ds=[1n];for(const p of ps){const n=ds.length;for(let i=0;i<n;i++)ds.push(ds[i]*BigInt(p));}
 let eligible=0,candidates=0,marks=new Set;const sqrtMax=Hmax*Hmax;
 const floor=(x,y)=>{let q=x/y;return x%y!==0n&&(x<0n)!==(y<0n)?q-1n:q;};
 function add(H,d){if(H<=offset||H>Hmax||(H-offset)%den)return;candidates++;const x=(H-offset)/den,f=1n+c*x;if(f%d||sqrt(f/d)**2n!==f/d)return;const F=(1n+a*x)*(1n+b*x)*f;if(sqrt(F)**2n===F)marks.add(String(x));}
 for(const d of ds){
  if(small.some((p,j)=>!valid[j][Number(d%BigInt(p))])||cp.some(p=>power(Number(d%BigInt(p)),(p-1)/2,p)!==1))continue;
  eligible++;const e=gcd(base,d),D=base*d/(e*e);if(D===1n){for(let u=1n;u<=h;u++)if(h*h%u===0n){const v=h*h/u;if((u+v)%2n===0n)add((u+v)/2n,d);}continue;}
  const s=sqrt(D);
  for(const g of gs){const m=(h/g)**2n, M=Number(m);let roots=rootTables.get(M);if(!roots){const head=new Int32Array(M).fill(-1),next=new Int32Array(M);for(let j=0;j<M;j++){const t=j*j%M;next[j]=head[t];head[t]=j;}roots={head,next};rootTables.set(M,roots);}
   for(let t=roots.head[Number(D%m)];t>=0;t=roots.next[t]){const r=BigInt(t);let P=-r,Q=m,p0=0n,p1=1n,q0=1n,q1=0n;
    for(;;){const j=floor(P+s+(Q<0n?1n:0n),Q),p=j*p1+p0,q=j*q1+q0,V=g*q;if(D*V*V>=sqrtMax)break;const H=g*(m*p+r*q);
      if(H>offset&&H*H-D*V*V===h*h)add(H,d);[p0,p1]=[p1,p];[q0,q1]=[q1,q];P=j*Q-P;Q=(D-P*P)/Q;if(!Q)throw Error("split field");}
   }
  }
 }
 return {abc:[A,B,String(C)],classes:ds.length,eligible,candidates,marks:[...marks].sort((u,v)=>BigInt(u)<BigInt(v)?-1:1)};
}
function control(){
 let count=0,positive=0;
 for(let a=1;a<8;a++)for(let b=a+1;b<=12;b++)for(let c=b+1;c<=15;c++){const o=generalProjection(a,b,c,1200n),m=[];for(let x=1;x<=1200;x++){let F=(1+a*x)*(1+b*x)*(1+c*x),y=Math.round(Math.sqrt(F));if(y*y===F)m.push(String(x));}if(m.join()!==o.marks.join())throw Error("small interval oracle");count++;positive+=m.length;}
 if(count!==378||positive!==110)throw Error("oracle count");return {count,positive};
}
function runPair(a,b,xBound,cBound,digits){const seed=squareRows(a,b,xBound,cBound),H=10n**BigInt(digits);let output=[],hist={},classes=0,candidates=0;
 for(const row of seed.rows){const r=generalProjection(a,b,Number(row.c),H);
   if(!row.marks.every(x=>r.marks.includes(String(x))))throw Error("absent original mark");
   hist[r.marks.length]=(hist[r.marks.length]||0)+1;classes+=r.classes;candidates+=r.candidates;if(r.marks.length>=4)output.push(r);}
 return {a,b,xBound,cBound,digits,incidences:seed.incidences,curves:seed.rows.length,hist,classes,candidates,output};}
if(process.argv[2]==="controls")console.log(JSON.stringify(control()));
else{const [a,b,xBound,cBound,digits]=process.argv.slice(2).map(Number);if(!a||!b||!xBound||!cBound||!digits)throw Error("Use: node arbitrary-projection.mjs a b xBound cBound digits");console.log(JSON.stringify(runPair(a,b,xBound,cBound,digits)));}
