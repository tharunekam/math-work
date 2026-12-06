import { readFileSync } from "node:fs";
function gcd(a,b){if(a<0n)a=-a;if(b<0n)b=-b;while(b){[a,b]=[b,a%b];}return a;}
function factors(x){const out=[];for(let p=2n;p*p<=x;p+=p===2n?1n:2n){let e=0;while(x%p===0n){x/=p;e++;}if(e)out.push([p,e]);}if(x>1n)out.push([x,1]);return out;}
function bound(P,Q){let p=BigInt(P),q=BigInt(Q);if(!(0n<p&&p<q))throw Error('ordered positive gaps');let scale=1n;for(const [l,e]of factors(gcd(p,q)))scale*=l**BigInt(2*Math.floor(e/2));
 p/=scale;q/=scale;const s=gcd(p,q),m=new Map;for(const d of [p,q,q-p])for(const [l,e]of factors(d))m.set(l,Math.max(e,m.get(l)||0));
 let K=1n;const local=[];for(const [l,e]of [...m].sort((a,b)=>a[0]<b[0]?-1:1)){let k;
 if(s%l===0n||e===1||(l===2n&&e===3))k=0;else if(e%2===0)k=2*e;else if(l===2n)k=Math.max(0,2*e-4);else k=2*e-2;
 K*=l**BigInt(k);local.push([String(l),e,k]);}
 const kappa=s%2n===0n||m.get(2n)===1?64n:1n,N=kappa*q*(q-p)**2n,g=gcd(N,K);
 return{original:[String(P),String(Q)],normalized:[String(p),String(q)],scale:String(scale),local,K:String(K),kappa:String(kappa),exp24Lower:[String(N/g),String(K/g)]};
}
function sqrtFloor(n){if(n<2n)return n;let q=1n<<BigInt(Math.ceil(n.toString(2).length/2));for(;;){const u=(q+n/q)/2n;if(u>=q)return q;q=u;}}
function dup(p,q,n,d){const f=(n*n-p*q*d*d)**2n,v=4n*n*d*(n-p*d)*(n-q*d);if(v===0n)return null;const k=gcd(f,v);return [f/k,v/k,k];}
function validate(){
 const observed={curves:0,positivePoints:0,testedDoubles:0,bonusAtTwo:0};
 for(let q=2n;q<=65n;q++)for(let p=1n;p<q;p++){
  const b=bound(p,q);if(b.scale!=='1')continue;observed.curves++;
  for(let den=1n;den<=5n;den++){const d=den*den;for(let n=1n;n<=(q+24n)*d;n++){
   if(gcd(n,d)!==1n)continue;const y=n*(n-p*d)*(n-q*d);if(y<=0n||sqrtFloor(y)**2n!==y)continue;
   const doubled=dup(p,q,n,d);if(!doubled)continue;observed.positivePoints++;
   if(b.kappa==='64'){if(doubled[1]%4n)throw Error('two-adic denominator');observed.bonusAtTwo++;}
   let v=doubled;for(let j=0;j<3;j++){const run=dup(p,q,v[0],v[1]);if(!run)break;
    if(BigInt(b.K)%run[2])throw Error('local inequality '+JSON.stringify(b));observed.testedDoubles++;v=run;}
  }}
 }
 return observed;
}
function frac(n,d=1n){const g=gcd(n,d);return[n/g,d/g];}
function localPotential(states,t){const first=new Map,list=[];while(!first.has(t)){first.set(t,list.length);list.push(t);t=states[t].next;}
 const start=first.get(t),cycle=list.slice(start);let n=0n,d=1n;
 for(const j of cycle){n=4n*n+BigInt(states[j].loss);d*=4n;}
 [n,d]=frac(n,d-1n);
 for(let i=start-1;i>=0;i--)[n,d]=frac(n+BigInt(states[list[i]].loss)*d,4n*d);
 return[n,d];}
function sharp(P,Q){
 const b=bound(P,Q),[p,q]=b.normalized.map(BigInt),s=gcd(p,q),weights=[],roots=[0n,p,q];
 function pow(a,n,l){let r=1n;a=(a%l+l)%l;while(n){if(n%2n)r=r*a%l;a=a*a%l;n/=2n;}return r;}
 for(const [ls,m]of b.local){const l=BigInt(ls);if(s%l===0n)continue;
  let u,v;for(let i=0;i<3;i++)for(let j=0;j<i;j++)if((roots[i]-roots[j])%l===0n){u=roots[i]-roots[j];v=roots[3-i-j]-roots[j];}
  if(u===undefined)throw Error('gap prime');
  if(l!==2n&&pow(-v,(l-1n)/2n,l)!==1n){weights.push([ls,m,'0','1','nonsplit']);continue;}
  if(l!==2n){const [n,d]=m%2?frac(3n*(BigInt(m)**2n-1n),2n*BigInt(m)):frac(3n*BigInt(m),2n);weights.push([ls,m,String(n),String(d),'split']);continue;}
  const states=[];for(let t=0;t<=m;t++){
   if(!t){states.push({loss:0,next:0});continue;}
   if(t===m){states.push({loss:2*m,next:0});continue;}
   if(t*2===m){states.push({loss:m+2,next:m});continue;}
   const f=2*Math.min(2*t,m),g=2+2*t;
   states.push({loss:Math.min(f,g),next:Math.min(m,Math.max(0,f-g))});
  }
  const after=[...new Set(states.map(row=>row.next))];let best=[0n,1n];
  for(const t of after){const z=localPotential(states,t);if(z[0]*best[1]>z[1]*best[0])best=z;}
  const[n,d]=frac(3n*best[0],best[1]);weights.push([ls,m,String(n),String(d),'dyadic']);
 }
 let exponent=1n;for(const w of weights)exponent=exponent/gcd(exponent,BigInt(w[3]))*BigInt(w[3]);
 let powered=null;if(exponent<=10000n){let den=1n;for(const[l,m,n,d]of weights)den*=BigInt(l)**(BigInt(n)*exponent/BigInt(d));
  powered=frac((BigInt(b.kappa)*q*(q-p)**2n)**exponent,den).map(String);}
 return{normalized:b.normalized,kappa:b.kappa,weights,power:String(exponent),exp24LowerToPower:powered};}
function localChecks(){
 let checked=0n,dyadic=0n;const vals=[5n,7n,11n];
 for(const l of [2n,3n,5n,7n])for(let m=1;m<=12;m++)for(const A of vals)for(const V of vals){
  if(A%l===0n||V%l===0n)continue;
  const U=l**BigInt(m)*A;
  function valuation(v){if(v<0n)v=-v;let e=0;while(v&&v%l===0n){v/=l;e++;}return e;}
  for(let t=0;t<=m+2;t++)for(let a=1n;a<3n*l;a++)for(let den=1n;den<=l;den++){
   const n=l**BigInt(t)*a,d=den;if(a%l===0n||gcd(n,d)!==1n)continue;
   const F=(n*n-U*V*d*d)**2n,G=4n*n*d*(n-U*d)*(n-V*d);if(!F||!G)continue;
   const s=Math.min(m,Math.max(0,valuation(n)-valuation(d))),actualLoss=Math.min(valuation(F),valuation(G)),newS=Math.min(m,Math.max(0,valuation(F)-valuation(G)));
   let loss,next;
   if(l!==2n){loss=2*s;next=2*Math.min(s,m-s);}
   else if(!s){loss=0;next=0;}
   else if(s===m){loss=2*m;next=0;}
   else if(s*2===m){loss=m+2;next=m;}
   else{const v=2*Math.min(2*s,m),w=2+2*s;loss=Math.min(v,w);next=Math.min(m,Math.max(0,v-w));}
   if(loss!==actualLoss||next!==newS)throw Error('local transition mismatch');
   checked++;if(l===2n)dyadic++;
  }
 }
 return{transitions:String(checked),dyadic:String(dyadic)};
}
function reductions(p0,q0,maxPrime=300){
 const primes=[];for(let l=3;l<=maxPrime;l+=2)if(!primes.some(t=>l%t===0))primes.push(l);
 const data=[];for(const l of primes){const p=Number(BigInt(p0)%BigInt(l)),q=Number(BigInt(q0)%BigInt(l));if(!p||!q||p===q)continue;
  const inv=Array(l).fill(0);for(let i=1;i<l;i++)inv[i]=i===1?1:(l-Math.floor(l/i)*inv[l%i]%l)%l;
  const mod=n=>(n%l+l)%l,ys=Array.from({length:l},()=>[]);for(let y=0;y<l;y++)ys[y*y%l].push(y);
  const pts=[];for(let x=0;x<l;x++)for(const y of ys[mod(x*(x-p)*(x-q))])pts.push([x,y]);
  function add(P,Q){if(!P||!Q)return P||Q;const[x,y]=P,[u,v]=Q;let m;
   if(u===x){if((y+v)%l===0)return null;m=mod((3*x*x-2*(p+q)*x+p*q)*inv[mod(2*y)]);}
   else m=mod((v-y)*inv[mod(u-x)]);
   const z=mod(m*m+p+q-x-u);return[z,mod(m*(x-z)-y)];}
  function mul(P,n){let a=null,b=P;while(n){if(n%2)a=add(a,b);b=add(b,b);n=Math.floor(n/2);}return a;}
  let exponent=pts.length+1;for(const [pB]of factors(BigInt(exponent))){const d=Number(pB);while(exponent%d===0&&pts.every(P=>!mul(P,exponent/d)))exponent/=d;}
  data.push([l,pts.length+1,exponent]);
 }return data;
}

function reductionAudit(){
 const rows=reductions(14904,15125,73).filter(r=>[7,41,73].includes(r[0]));
 if(JSON.stringify(rows)!==JSON.stringify([[7,12,6],[41,48,12],[73,72,12]]))throw Error('finite group exponents');
 if(48841n*(7n*41n*73n)**6n*25n**54n<=40095n*68n**54n)throw Error('1/16 inequality');
 return rows;
}
const input=JSON.parse(readFileSync(new URL('./receipt.json',import.meta.url),'utf8'));
const actual={samples:input.samples.map(r=>({original:r.original,coarse:bound(...r.original),sharp:sharp(...r.original)})),pointAudit:validate(),localAudit:localChecks(),reductionAudit:reductionAudit()};
if(JSON.stringify(actual)!==JSON.stringify(input))throw Error('replay mismatch');
console.log(JSON.stringify({curves:actual.samples.length,pointAudit:actual.pointAudit,localAudit:actual.localAudit}));
