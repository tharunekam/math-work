function gcdNumber(a,b) { while (b) [a,b]=[b,a%b]; return a; }
function gcdBig(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b)[a,b]=[b,a%b];return a;}
function rootFloor(n,k){
  if(n<0n)throw Error("negative radicand");if(n<2n)return n;
  let x=1n<<BigInt(Math.ceil(n.toString(2).length/k)),K=BigInt(k);
  while(true){let y=((K-1n)*x+n/x**(K-1n))/K;if(y>=x)return x;x=y;}
}
function primeList(max){
 const flags=new Uint8Array(max+1),pr=[];for(let n=2;n<=max;n++)if(!flags[n]){pr.push(n);for(let k=n*n;k<=max;k+=n)flags[k]=1;}return pr;}
function mwSieve(edges,K,axes,first,last){
 const primes=primeList(997).filter(p=>p%3===1), fields=primes.map(p=>{
  const inv=new Int32Array(p),cube=new Int32Array(p),isCube=new Uint8Array(p);inv[1]=1;
  for(let i=2;i<p;i++)inv[i]=p-(Math.floor(p/i)*inv[p%i])%p;
  for(let i=0;i<p;i++){cube[i]=i**3%p;isCube[cube[i]]=1;}return {p,inv,cube,isCube};
 });
 const width=2*K+1,whole=width*width,acc={first,last,K,axes,strip_axes:0,coefficient_vectors:0,modular_survivors:0,extra_survivors:0,old_generators:0,exact_extra:0,extra_positive_columns:0,identities:0,repeated_known:0,other:[],witnesses:[],max_primes_examined:0};
 for(let si=first;si<last;si++)for(const axis of axes){
  const s=edges[si], ids=axis===0?[0,1,2]:axis===1?[0,2,1]:[1,2,0];
  const [a,b,c,d,e,f]=[...ids.map(i=>s[i]),...ids.map(i=>s[i+3])];
  const D=b**3-a**3,E=c**3-a**3;
  if(D!==e**3-d**3||E!==f**3-d**3)throw Error("bad seed");
  let live=Array.from({length:whole},(_,j)=>j).filter(j=>{const i=Math.floor(j/width)-K,n=j%width-K;return !(i===0&&n===0||i===1&&n===0||i===0&&n===1);});
  acc.strip_axes++;acc.coefficient_vectors+=whole;acc.identities++;acc.old_generators+=2;let count=0;
  for(const field of fields){
   if(!live.length)break;
   const {p,inv,cube,isCube}=field,dd=D%p,ee=(E%p+p)%p;
   if(!dd||!ee||dd===ee)continue;
   const mod=v=>{const r=v%p;return r<0?r+p:r;};
   const map=(x,y)=>{let den=inv[mod(y-x)];if(!den)throw Error("bad reduction");return mod(12*dd*den)*p+mod(36*dd*mod(y+x)*den);};
   function add(U,V){if(U<0)return V;if(V<0)return U;
    const x=Math.floor(U/p),y=U%p,u=Math.floor(V/p),v=V%p;
    if(x===u&&mod(y+v)===0)return -1;
    const m=x===u?mod(3*x*x*inv[mod(2*y)]):mod((v-y)*inv[mod(u-x)]);
    const z=mod(m*m-x-u);return z*p+mod(m*(x-z)-y);
   }
   function multiples(P){const arr=new Int32Array(width);arr[K]=-1;let v=-1;
    for(let j=1;j<=K;j++){v=add(v,P);arr[K+j]=v;arr[K-j]=v<0?-1:Math.floor(v/p)*p+mod(-(v%p));}return arr;
   }
   const A=multiples(map(a,b)),B=multiples(map(d,e));let good=0;
   for(const j of live){
    const point=add(A[Math.floor(j/width)],B[j%width]);let ok=point<0;
    if(!ok){const x=Math.floor(point/p);if(!x)ok=true;else{
     const y=point%p,U=mod((y-36*dd)*inv[mod(6*x)]);ok=!!isCube[(cube[U]+ee)%p];
    }}if(ok)live[good++]=j;
   }
   live.length=good;count++;
  }
  acc.max_primes_examined=Math.max(acc.max_primes_examined,count);
  acc.modular_survivors+=live.length+3;acc.extra_survivors+=live.length;
  const DB=BigInt(D),EB=BigInt(E),O=[1n,1n,0n];
  const norm=t=>{let g=t.reduce(gcdBig,0n);if(!g)throw Error("zero point");if((t[2]||t[0])<0n)g=-g;return t.map(v=>v/g);};
  const dot=(u,v,w)=>u[0]*v[0]*w[0]-u[1]*v[1]*w[1]+DB*u[2]*v[2]*w[2];
  const neg=u=>u[2]===0n?O:[-u[1],-u[0],u[2]];
  function plus(u,v){if(u[2]===0n)return v;if(v[2]===0n)return u;
   let w;if(u.every((e,j)=>e===v[j])){if(u.includes(0n))return neg(u);const t=norm([-(u[1]**2n),-(u[0]**2n),0n]),A=dot(t,t,t),B=3n*dot(u,t,t);w=u.map((h,i)=>A*h-B*t[i]);}
   else{const A=dot(u,u,v),B=dot(u,v,v);w=u.map((h,i)=>B*h-A*v[i]);}return neg(norm(w));
  }
  function mul(P,n){if(n<0)return mul(neg(P),-n);let t=O;while(n){if(n%2)t=plus(t,P);n=Math.floor(n/2);if(n)P=plus(P,P);}return t;}
  for(const j of live){const i=Math.floor(j/width)-K,n=j%width-K;
   const v=plus(mul([BigInt(a),BigInt(b),1n],i),mul([BigInt(d),BigInt(e),1n],n));if(dot(v,v,v)!==0n)throw Error("exact curve");
   acc.exact_extra++;const [x,y,q]=v;if(!q){acc.identities++;continue;}if(x<=0n||y<=0n)continue;
   const R=x**3n+EB*q**3n;if(R<=0n)continue;const z=rootFloor(R,3);if(z**3n!==R)continue;
   if((x===BigInt(a)*q&&y===BigInt(b)*q)||(x===BigInt(d)*q&&y===BigInt(e)*q)){acc.repeated_known++;continue;}
   acc.extra_positive_columns++;const vals=[x,y,z],ordered=[null,null,null];ids.forEach((k,j)=>ordered[k]=vals[j]);const hit={strip:s,axis,i,n,q:String(q),third:ordered.map(String)};
   if(new Set([...s.map(v=>BigInt(v)*q),...vals]).size===9)acc.witnesses.push(hit);else acc.other.push(hit);
  }
 }return acc;
}
// Read the exact raw strip atlas written by atlas100000/search.cjs.
const fs=require("node:fs");
const [path,bound,chunkArg]=process.argv.slice(2),K=Number(bound),chunk=Number(chunkArg);
if(!Number.isInteger(K)||K<1||!Number.isInteger(chunk)||chunk<1)throw Error("require positive integral coefficient bound and chunk size");
const raw=fs.readFileSync(path,"utf8").trim().split(/\n/).map(s=>s.trim().split(/\s+/).map(Number));
const strips=[...new Map(raw.map(s=>{const g=s.reduce(gcdNumber),u=s.map(v=>v/g);return [u.join(","),u];})).values()];
const results=[];for(let i=0;i<strips.length;i+=chunk)results.push(mwSieve(strips,K,[0,1,2],i,Math.min(i+chunk,strips.length)));
console.log(JSON.stringify(results,null,2));
