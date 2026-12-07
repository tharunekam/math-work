const PERIOD=Number(new URL(import.meta.url).searchParams.get("period") ?? 13967553600);
if(!Number.isSafeInteger(PERIOD)||PERIOD<=0||PERIOD%2)throw Error("invalid exponent period");
const HALF=PERIOD/2;
const INITIAL_PHASES=new Map([[5,0],[7,0],[13,1],[17,0],[97,2]]);
const numGcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a};
function sieve(n){const flags=new Uint8Array(n+1),ps=[];for(let p=2;p<=n;p++)if(!flags[p]){ps.push(p);if(p*p<=n)for(let i=p*p;i<=n;i+=p)flags[i]=1}return ps}
function pow(b,n,p){let a=1;while(n){if(n%2)a=a*b%p;b=b*b%p;n=Math.floor(n/2)}return a}
function factors(n){let fs=[];for(let p=2;p*p<=n;p++)if(n%p===0){fs.push(p);while(n%p===0)n/=p}if(n>1)fs.push(n);return fs}
function getOrder(a,p,fs){let n=p-1;for(let d of fs)while(n%d===0&&pow(a,n/d,p)===1)n/=d;return n}
function logpair(g,e,p){const s=Math.ceil(Math.sqrt(e)),lookup=new Map();let v=1;for(let j=0;j<s;j++){lookup.set(v,j);v=v*g%p}const step=pow(pow(g,s,p),p-2,p);return [2,3].map(target=>{let v=target;for(let i=0;i<=s;i++,v=v*step%p)if(lookup.has(v))return (i*s+lookup.get(v))%e;throw Error('log')})}
function primes(limit){let out=[];for(let p of sieve(limit)){
if(p<=3||pow(2,PERIOD,p)!==1||pow(3,PERIOD,p)!==1)continue;
let fs=factors(p-1),n=getOrder(2,p,fs),m=getOrder(3,p,fs),e=n/numGcd(n,m)*m,I=(p-1)/e;let primitive=2;while(fs.some(q=>pow(primitive,(p-1)/q,p)===1))primitive++;
let g=pow(primitive,I,p),[a,b]=logpair(g,e,p),phase=-1,locked=INITIAL_PHASES.has(p);if(locked){let a0=a,b0=b,u=1;
if([13,17,97].includes(p))for(let j=2;j<e;j++)if(numGcd(j,e)===1){let A=a*j%e,B=b*j%e;if(A<a0||A===a0&&B<b0){a0=A;b0=B;u=j}}
let target=INITIAL_PHASES.get(p);for(let c=0;c<e;c++)if(c*u%e===target){phase=c;break}}
out.push({p,e,a,b,I,primitive,g,locked,phase,restricted:(p-1)%7===0&&I%7!==0})}
return out.sort((r,s)=>r.e-s.e||r.p-s.p)}
function rng(seed){let state=seed>>>0;function next(){state^=state<<13;state^=state>>>17;state^=state<<5;return state>>>0}return n=>((next()%2048)*4294967296+next())%n}
function value(r,k,l){return (r.a*(k%r.e)+r.b*(l%r.e))%r.e}
function children(k,l){return [[k,l],[k+HALF,l],[k,l+HALF],[k+HALF,l+HALF]]}
function tryset(R){return (k,l)=>k%7===0&&l%7===0||R.some(r=>value(r,k,l)===r.phase)}
function fit(R,train,passes,round){let rows=R.map(r=>Int32Array.from(train,([k,l])=>value(r,k,l))),counts=new Uint16Array(train.length),hits=Array.from({length:R.length},()=>[]),ct=0;for(let j=0;j<R.length;j++){let r=R[j];if(r.phase<0)continue;for(let i=0;i<train.length;i++)if(rows[j][i]===r.phase){counts[i]++;hits[j].push(i)}}
let w=new Int32Array(Math.max(...R.map(r=>r.e))),touched=[],bestUncovered=Infinity,stall=0;
for(let pass=0;pass<passes;pass++){let order=R.map((_,i)=>i).filter(j=>!R[j].locked);if(pass%3===1)order.reverse();if(pass%3===2){let rand=rng(1129+round*1103+pass);for(let i=order.length-1;i>=1;i--){let j=rand(i+1);[order[i],order[j]]=[order[j],order[i]]}}
let diff=0;for(let j of order){let r=R[j],codes=rows[j],prev=r.phase;for(let i of hits[j])counts[i]--;let b=prev,v=0;for(let i=0;i<train.length;i++){if(counts[i]!==0)continue;let c=codes[i];if(r.restricted&&c%7!==0)continue;if(w[c]===0)touched.push(c);w[c]++;if(w[c]>v||(w[c]===v&&c===prev)){v=w[c];b=c}}
if(b<0)b=0;
for(let c of touched)w[c]=0;touched.length=0;r.phase=b;let hs=[];for(let i=0;i<train.length;i++)if(codes[i]===b){counts[i]++;hs.push(i)}hits[j]=hs;if(prev!==b)diff++}
let missing=0;for(let c of counts)if(!c)missing++;ct=pass+1;if(missing<bestUncovered){bestUncovered=missing;stall=0}else stall++;if(missing===0||stall>=5||diff===0)break}
return {passes:ct,uncovered:bestUncovered}}
function candidateTraining(R,n,seed,box=false){let rd=rng(seed),out=[],locked=tryset(R.filter(r=>r.locked)),used=new Set();for(let t=0;out.length<n;t++){let k=box?(t%400):rd(HALF),l=box?Math.floor(t/400):rd(HALF);if(locked(k,l))continue;let key=k+','+l;if(used.has(key))continue;used.add(key);out.push([k,l])}return out}
function inspect(R,cells){let hit=tryset(R),whole=0,childrenHit=0,firstMiss=[];for(let [k,l]of cells){let n=children(k,l).reduce((sum,[a,b])=>sum+Number(hit(a,b)),0);whole+=n===4;childrenHit+=n;if(n!==4&&firstMiss.length<250)firstMiss.push([k,l])}return {cells:cells.length,whole,childrenHit,firstMiss}}
function run(limit,rounds,start,size,passes){let R=primes(limit),training=candidateTraining(R,start,842531),log=[],latest;let hold=candidateTraining(R,12000,7342451);for(let s=0;s<rounds;s++){let flat=training.flatMap(([k,l])=>children(k,l)),fitReceipt=fit(R,flat,passes,s),base=inspect(R,training),outside=inspect(R,hold);log.push({round:s,training:training.length,fit:fitReceipt,whole:base.whole,heldout:outside.whole,heldoutChildren:outside.childrenHit});let next=candidateTraining(R,2500,77421+s*130027);let bad=inspect(R,next).firstMiss.slice(0,size);if(s+1<rounds)training.push(...bad);else latest=bad.slice(0,12)}
return {period:PERIOD,half:HALF,primeLimit:limit,primeCount:R.length,log,holdout:hold.length,exampleCounterCells:latest,training,rows:R.map(r=>[r.p,r.e,r.a,r.b,r.phase,r.I,r.primitive])}}
if(process.argv[1]===new URL(import.meta.url).pathname) {
  console.log(JSON.stringify(run(200000,8,110,60,10)));
}
export {primes, value, children, inspect, candidateTraining, tryset, fit, run, pow, rng, PERIOD, HALF};
