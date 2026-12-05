// node two-exceptions-three.mjs coupled-ternary-primitive-parts.json exceptional-periods-refined.json at-least-two-exceptional.json
import {readFileSync} from 'node:fs';
const PROOFS={
  "14759": [
    [
      "157",
      1,
      "2"
    ]
  ],
  "33721": [
    [
      "281",
      1,
      "2"
    ]
  ],
  "41413": [
    [
      "29",
      1,
      "2"
    ],
    [
      "17",
      1,
      "2"
    ]
  ],
  "1955819": [
    [
      "33721",
      1,
      "2"
    ]
  ],
  "2364733540764495513965157425968793117": [
    [
      "92554612070909833633",
      1,
      "2"
    ]
  ],
  "92554612070909833633": [
    [
      "23676003595327",
      1,
      "2"
    ]
  ],
  "23676003595327": [
    [
      "14669147209",
      1,
      "2"
    ]
  ],
  "14669147209": [
    [
      "14759",
      1,
      "2"
    ],
    [
      "41413",
      1,
      "2"
    ]
  ]
};
const QUADRATIC={"n":"342249318383371139020458697145863564912038901","a":"5","f":[["2",1],["37",1],["1955819",1],["2364733540764495513965157425968793117",1]]};
const S=1n<<72n;
const ceil=(a,b)=>(a+b-1n)/b;
function check(ok,msg){if(!ok)throw Error(msg)}
function gcd(a,b){while(b)[a,b]=[b,a%b];return a}
function pow(a,b,n){let z=1n;for(;b;b/=2n,a=a*a%n)if(b%2n)z=z*a%n;return z}
function prime(n,proven){
 if(n<10000n){check(n>=2n,'bad small');for(let i=2n;i*i<=n;i++)check(n%i!==0n,'composite small');return}
 if(proven.has(String(n)))return;
 const rows=PROOFS[String(n)];check(!!rows,'missing certificate');
 let F=1n;const qs=new Set;
 for(const [q,k,base] of rows){
  check(!qs.has(q)&&Number.isSafeInteger(k)&&k>0,'bad exponent');qs.add(q);
  const r=BigInt(q),a=BigInt(base);check(r<n,'nondecreasing descent');prime(r,proven);
  F*=r**BigInt(k);check((n-1n)%F===0n,'not a divisor');
  check(pow(a,n-1n,n)===1n&&gcd(pow(a,(n-1n)/r,n)+n-1n,n)===1n,'Pocklington');
 }
 check(F*F>n,'insufficient Pocklington coverage');proven.add(String(n));
}
function cost(Q,p){
 let a=0n,b=16n*S;while(a+1n<b){const c=(a+b)/2n;if(c**3n*Q**4n>=864n*S**3n)b=c;else a=c}
 const s=ceil(48n*S,p),m=s>b?s:b,lin=ceil(2n*S,Q);return m<lin?m:lin;
}
function fib(n){let a=0n,b=1n;while(n-->0)[a,b]=[b,a+b];return a}
function count(rem,B){let n=0;while(rem>=B){n++;rem/=B}return n}
function peak(Q,p){
 const f=[0n,1n];for(let i=2;i<=12*Q;i++)f.push((f[i-1]+f[i-2])%p);
 const peaks=[];
 for(let h=0;h<6;h++)for(let g=0;g<6;g++){
  const ys=Array.from({length:Q},(_,k)=>f[2*g+12*k]**2n%p),hist=new Map;let m=0;
  for(let i=0;i<Q;i++)for(const y of ys){const z=(f[2*h+12*i]+y)%p,c=(hist.get(z)||0)+1;hist.set(z,c);if(c>m)m=c}
  peaks.push(m)
 }return peaks;
}
function lucasRing(a,e,n){const mod=x=>(x%n+n)%n;function mul(X,Y){const [u,v]=X,[s,t]=Y;return [mod(u*s-v*t),mod(u*t+v*s+a*v*t)]}let r=[1n,0n],b=[0n,1n];for(;e;e/=2n,b=mul(b,b))if(e%2n)r=mul(r,b);return r};function lucasNorm(a,row,n){const x=(row[0]-1n+n)%n,y=row[1];return (x*x+a*x*y+y*y)%n}function admitLucasCertificate(r,proven){
 const n=BigInt(r.n),a=BigInt(r.a);check(n%2n===1n&&gcd(a*a-4n,n)===1n,'quadratic discriminant');
 const full=lucasRing(a,n+1n,n);check(full[0]===1n&&full[1]===0n,'quadratic identity');
 let F=1n;const qs=new Set;
 for(const [s,k] of r.f){const q=BigInt(s);check(!qs.has(s)&&k>0&&Number.isSafeInteger(k),'duplicate quadratic divisor');
 qs.add(s);prime(q,proven);F*=q**BigInt(k);check((n+1n)%F===0n,'quadratic order divisor');
 const power=lucasRing(a,(n+1n)/q,n);check(gcd(n,lucasNorm(a,power,n))===1n,'quadratic unit witness')
 }
 check((F-1n)**2n>n,'quadratic factor too small');proven.add(String(n));return {n:String(n),trace:String(a),F:String(F)};
}
function compressedPeak(Q,p,bits=17){
 const f=[0n,1n],size=2**bits,mask=size-1,mb=BigInt(mask);
 for(let i=2;i<=12*Q;i++)f.push((f[i-1]+f[i-2])%p);
 const vals=kind=>{const ids=[],lists=[],catalog=new Map;for(let h=0;h<6;h++){
 const a=new Uint32Array(Q);for(let k=0;k<Q;k++){const z=f[2*h+12*k];a[k]=Number((kind?(z*z)%p:z)&mb)}a.sort();
 const s=a.join(',');let id=catalog.get(s);if(id===undefined){id=lists.length;catalog.set(s,id);lists.push(a)}ids.push(id)
 }return {ids,lists}};
 const x=vals(0),y=vals(1),out=[];let max=0;
 for(const xx of x.lists){const rr=[];for(const yy of y.lists){const hist=new Uint32Array(size);for(let i=0;i<xx.length;i++){const a=xx[i];for(let j=0;j<yy.length;j++)hist[(a+yy[j])&mask]++}
 let high=0,sh=Number(p&mb);for(let i=0;i<size;i++){const v=hist[i]+hist[(i+sh)&mask];if(v>high)high=v}rr.push(high);if(high>max)max=high
 }out.push(rr)}
 return {xi:x.ids,yi:y.ids,compressed:out,peak:max};
}function extendTernary(row,prior,bits){
 const D=row.true_period,Q=BigInt(3**row.j),B=2**bits,B0=row.trial_cutoff+1;let rem=BigInt(row.residual);
 for(const item of prior.details){const n=BigInt(item.piece);while(rem%n===0n)rem/=n}
 if(rem===1n||B<B0)return null;const factors=[],small=[];
 for(let f=2;f<=400;f++)if(!small.some(p=>f%p===0))small.push(f);
 const seq=[];for(const start of (D%4===0?[D+1,D/2-1]:[D+1])){
 const first=Math.max(0,Math.ceil((B0-start)/D)),last=Math.floor((B-start)/D);
 const steps=small.filter(p=>D%p!==0).map(p=>{let k=0;while((start%p+(D%p)*k)%p!==0)k++;return [p,k]});
 const size=1<<19;let tested=0;const hits=[];
 for(let lo=first;lo<=last;lo+=size){const len=Math.min(size,last-lo+1),blocked=new Uint8Array(len);
 for(const [p,k] of steps){let i=(k-lo%p+p)%p;for(;i<len;i+=p)blocked[i]=1}
 for(let i=0;i<len;i++){if(blocked[i])continue;const v=start+D*(lo+i),split=v%5===1||v%5===4;if((start===D+1)!==split)continue;
 tested++;if(rem%BigInt(v)===0n)hits.push(String(v))}}
 seq.push({start,first,last,tested,hits});factors.push(...hits)
 }
 let r=rem,charge=0n;for(const s of new Set(factors)){const p=BigInt(s);charge+=cost(Q,p);while(r%p===0n)r/=p}
 const old=count(rem,BigInt(B0)),fresh=count(r,BigInt(B+1));charge+=BigInt(fresh)*cost(Q,BigInt(B+1));
 const prev=BigInt(old)*cost(Q,BigInt(B0)),saving=prev>charge?prev-charge:0n;return {D,Q:String(Q),B,B0,seq,old,fresh,saving:String(saving)}
}function run(table,refined,prior){const checked=new Set,lucas=admitLucasCertificate(QUADRATIC,checked);
 const den=refined.ternary.rows.find(x=>x.D===2916),piece=den.details.find(x=>x.piece===QUADRATIC.n),row=table.items.find(x=>x.true_period===2916);
 check(!piece.certified&&piece.quota===4&&BigInt(row.residual)%BigInt(piece.piece)===0n,'incorrect prior ternary slot');
 const q=243n,peaks=peak(Number(q),BigInt(piece.piece)),newCost=ceil(BigInt(Math.max(...peaks))*S,q*q);
 const oneSaving=4n*cost(q,BigInt(row.trial_cutoff+1))-newCost;
 let survive=BigInt(prior.ternary_survival)+oneSaving;const more=[];
 for(const p of refined.ternary.rows.find(x=>x.D===8748).details.filter(x=>x.certified)){
 const q=729n,m=compressedPeak(Number(q),BigInt(p.piece)),price=ceil(BigInt(m.peak)*S,q*q),saved=BigInt(p.charge)-price;
 check(saved>0n,'higher cost');survive+=saved;more.push({p:p.piece,...m,saved:String(saved)})
 }
 const scans=[];for(const r of table.items.filter(x=>x.j>=6)){
 const old=refined.ternary.rows.find(x=>x.D===r.true_period),v=extendTernary(r,old,r.j===10?40:38);if(v){survive+=BigInt(v.saving);scans.push(v)}
 }
 check(survive*27n>4n*S,'shared 27-primary order');check((survive-BigInt(prior.ternary_survival))*81n>2n*S,'private four-digit margin');
 return {scale:String(S),prior:prior.ternary_survival,survive:String(survive),lucas,verified_nontrivial_nodes:checked.size,peaks,oneSaving:String(oneSaving),more,scans}
}
const args=process.argv.slice(2).map(s=>JSON.parse(readFileSync(s,'utf8')));console.log(JSON.stringify(run(...args),null,2));