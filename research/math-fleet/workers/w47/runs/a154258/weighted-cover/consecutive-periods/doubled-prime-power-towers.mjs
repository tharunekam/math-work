// Replay with node doubled-prime-power-towers.mjs five-seven-mixed-primitive-parts.json
import {readFileSync} from "node:fs";

const SCALE=1n<<72n;
const up=(n,d)=>(n+d-1n)/d;
const logfloor=n=>BigInt(n.toString(2).length-1);
function floorCube(n){let r=1n<<((logfloor(n)+3n)/3n);for(;;){const t=(2n*r+n/(r*r))/3n;if(t>=r)return r;r=t}}
function charge(Q,p){const geometry=up(10n*SCALE,Q*floorCube(Q)),characteristic=up(48n*SCALE,p),linear=up(2n*SCALE,Q);return linear<(geometry>characteristic?geometry:characteristic)?linear:(geometry>characteristic?geometry:characteristic)}
function lucas(n){function fib(k){if(k===0)return [0n,1n];const [a,b]=fib(Math.floor(k/2));const c=a*(2n*b-a),d=a*a+b*b;return k%2?[d,c+d]:[c,d]}const [f,g]=fib(n);return 2n*g-f}

function fibMod(n,p){
 if(n===0)return [0n,1n];const [a,b]=fibMod(Math.floor(n/2),p),c=a*(2n*b-a+p)%p,d=(a*a+b*b)%p;return n%2===0?[c,d]:[d,(c+d)%p]
}
function stateRet(d,p){const [a,b]=fibMod(d,p);return a===0n&&b===1n}
function exactPeriod(q,D,p){return stateRet(D,p)&&[2,3,q].filter(k=>D%k===0).every(k=>!stateRet(D/k,p))}
function trial(q,Q,m,v,B0=100000){
 const pows=2**v,mul=pows*m*Q;const L=lucas(Q);
 let rem=v===1?(m===1?L:L*L+3n):(m===1?fibMod(Q,1n<<BigInt(2*Q))[0]:L*L+1n);
 const small=[],upper=mul*B0+1;
 const seqs=v===1?[mul+1]:[mul/2-1,mul+1];
 // Merge increasing streams, so a composite can be removed only after every smaller possible prime factor.
 for(let n=0;n<=B0;n++)for(const start of seqs){const val=start+mul*n;if(val>upper)continue;const p=BigInt(val);if(rem%p)continue;while(rem%p===0n)rem/=p;if(exactPeriod(q,mul,p))small.push(p);}
 const cutoff=BigInt(upper),quota=logfloor(rem)/logfloor(cutoff);
 if(v===2&&q===5&&Q===5&&m===1)small.push(5n);
 return {small,quota,cutoff}
}
function maxima(Q,p){const f=[0n,1n];for(let i=2;i<12*Q;i++)f.push((f[i-1]+f[i-2])%p);
 const res=[];for(let h=0;h<6;h++)for(let g=0;g<6;g++){const ys=Array.from({length:Q},(_,k)=>f[2*g+12*k]**2n%p),vals=new Map;let best=0;for(let i=0;i<Q;i++){const x=f[2*h+12*i];for(const y of ys){let z=x+y;if(z>=p)z-=p;const v=(vals.get(z)||0)+1;vals.set(z,v);if(v>best)best=v}}res.push(best)}
 return res
}

function deepJoint(q,Q,h,g,primes,depth){
 const N=Q*Q,table=[],sizes=[];
 for(const s of primes){const p=BigInt(s),f=[0n,1n];for(let i=2;i<12*Q;i++)f.push((f[i-1]+f[i-2])%p);const c=new Uint32Array(N),cat=new Map;const ys=Array.from({length:Q},(_,k)=>f[2*g+12*k]**2n%p);let k=0;for(let i=0;i<Q;i++){const x=f[2*h+12*i];for(const y of ys){let z=x+y;if(z>=p)z-=p;let j=cat.get(z);if(j===undefined){j=cat.size;cat.set(z,j)}c[k++]=j}}table.push(c);sizes.push(cat.size)}
 const freq=sizes.map(n=>new Uint32Array(n));let best=N,steps=0;
 function cover(prefix,live){
  steps++;const caps=[];for(let t=prefix;t<primes.length;t++){const f=freq[t];f.fill(0);let mx=0;for(const i of live){const x=++f[table[t][i]];if(x>mx)mx=x}caps.push(mx)}
  const remain=caps.reduce((a,b)=>a+b,0);if(live.length-remain>=best)return;
  if(prefix===depth){best=live.length-remain;return}
  const tail=remain-caps[0],options=[];for(let j=0;j<freq[prefix].length;j++){const v=freq[prefix][j];if(v&&live.length-v-tail<best)options.push([v,j])}options.sort((a,b)=>b[0]-a[0]);
  for(const [v,j] of options){if(live.length-v-tail>=best)break;cover(prefix+1,live.filter(i=>table[prefix][i]!==j))}
 }
 cover(0,Uint32Array.from({length:N},(_,i)=>i));return [best,steps]
}
function middle5(j,bits=18){
 const Q=5**j,B=Q*2**bits;if(!Number.isSafeInteger(B))throw Error('threshold');
 const small=[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97];
 const rows=[];for(const tie of [2,4,6,12]){
  const D=tie*Q,nmax=Math.floor((B-1)/D),blocked=new Uint8Array(nmax+1);
  for(const p of small){const a=D%p;if(a===0)continue;let k=0;while((a*k+1)%p!==0)k++;for(;k<=nmax;k+=p)blocked[k]=1}
  let tested=0;const possible=[];
  const bitsD=D.toString(2);
  for(let k=1;k<=nmax;k++)if(!blocked[k]){const pp=1+D*k,p=BigInt(pp);tested++;let x=0n,y=1n;for(const s of bitsD){const a=x*(2n*y-x+p)%p,b=(x*x+y*y)%p;if(s==='0'){x=a;y=b}else{x=b;y=(a+b)%p}}if(x===0n&&y===1n)possible.push(String(pp))}
  rows.push({D,candidates:nmax,screened:tested,possible});
 }
 return {j,Q,B,rows};
}
function trueCap(q,p){
 const Q=BigInt(q);let l=0n,h=16n*SCALE;
 while(l+1n<h){const r=(l+h)/2n;if(r**3n*Q**4n>=864n*SCALE**3n)h=r;else l=r}
 const a=up(48n*SCALE,p),b=up(2n*SCALE,Q),m=a>h?a:h;
 return m<b?m:b;
}
function bounds(q,table,joint,middle,sevenFourth){
 const Q0=joint.den;let low=BigInt(joint.lower)*SCALE/BigInt(Q0),known=0n,unknown=0n;
 for(const r of table.filter(r=>r.q===q)){
  const Q=q**r.j;
  if(r.j>joint.j)for(const p of r.explicit_primes)known+=trueCap(Q,BigInt(p));
  unknown+=BigInt(r.extra_prime_quota)*trueCap(Q,BigInt(r.trial_cutoff+1));
 }
 let midd=0n,tail=up(SCALE,500n);const middleTrace=[];
 if(q===5){
  for(const row of middle){
   const Q=BigInt(row.Q),B=BigInt(row.B),K=(20n+21n*(Q-Q/5n))/(5n*logfloor(B));let m=K*trueCap(Q,B);
   for(const s of row.rows)for(const p of s.possible)m+=trueCap(Q,BigInt(p));
   midd+=m;middleTrace.push([row.j,String(K),String(m)])
  }
 }
 if(q===7)midd+=BigInt(sevenFourth.upper);
 const stop=q===5?middle[middle.length-1].j:4;
 const general=[];
 for(let j=stop+1;j<=18;j++){
  const Q=BigInt(q)**BigInt(j),K=(20n+42n*Q)/(10n*logfloor(2n*Q-1n));
  const geom=up(10n*K*SCALE,Q*floorCube(Q)),ch=up((220n+48n*(1n+logfloor(Q)))*SCALE,Q),lo=up(2n*K*SCALE,Q);
  const cost=lo<geom+ch?lo:geom+ch;tail+=cost;general.push([j,String(cost)]);
 }
 const survive=low-known-unknown-midd-tail;
 if(survive<=0n)throw Error('inconclusive');
 return {q,joint_grid:Q0,joint_surviving:joint.lower,known_extra:String(known),unknown:String(unknown),middle:String(midd),tail:String(tail),survive:String(survive),fraction:Number(survive)/Number(SCALE),middleTrace,general}
}
function scalarTower(q){
 let total=up(SCALE,500n),all=[];for(let j=1;j<=18;j++){
  const Q=BigInt(q)**BigInt(j);let cost=0n;const trials=[];
  if(Q<=3125n){
   for(const m of [1,3])for(const v of [1,2]){const row=trial(q,Number(Q),m,v),r=[];for(const p of row.small){const num=Q<=125n?BigInt(Math.max(...maxima(Number(Q),p))):null;cost+=num!==null?up(num*SCALE,Q*Q):charge(Q,p);r.push([String(p),num===null?null:Number(num)])}
     cost+=row.quota*charge(Q,row.cutoff);trials.push({m,v,known:r,quota:String(row.quota),cutoff:String(row.cutoff)})}
  }else{
   const K=(20n+42n*Q)/(10n*logfloor(2n*Q-1n)),geom=up(10n*K*SCALE,Q*floorCube(Q)),ch=up((220n+48n*(1n+logfloor(Q)))*SCALE,Q),lin=up(2n*K*SCALE,Q);cost=lin<geom+ch?lin:geom+ch
  }total+=cost;all.push({j,Q:String(Q),upper:String(cost),trials})
 }
 
 return {q,upper:String(total),layers:all}
}
function run(table){
 const smallJoint=[];
 for(const [q,j] of [[5,3],[7,2]]){
  const primes=table.items.filter(r=>r.q===q&&r.j<=j).flatMap(r=>r.explicit_primes).sort((x,y)=>BigInt(x)<BigInt(y)?-1:1);
  const cells=[];for(let a=0;a<6;a++)for(let b=0;b<6;b++)cells.push(deepJoint(q,q**j,a,b,primes,6));
  smallJoint.push({q,j,ps:primes,cells,lower:Math.min(...cells.map(x=>x[0])),den:q**(2*j)});
 }
 const middle=[6,7,8,9,10].map(j=>middle5(j));
 const sevenFourth=scalarTower(7).layers[3];
 const special=[5,7].map(q=>bounds(q,table.items,smallJoint.find(r=>r.q===q),middle,sevenFourth));
 const others=[];
 for(let q=11;q<1024;q++){
   let prime=true;for(let p=2;p*p<=q;p++)if(q%p===0){prime=false;break}
   if(!prime)continue;
   const result=scalarTower(q);
   if(BigInt(result.upper)*100n>=82n*SCALE)throw Error("q >= 11 finite certificate "+q);
   others.push(result);
 }
 return {scale:String(SCALE),q57:special,joint:smallJoint,official_input:"4be5020c4dd8fabde4f7af2702ebcec6d7fd8097",middle,sevenFourth,other_finite:others};
}
const table=JSON.parse(readFileSync(process.argv[2],"utf8"));
console.log(JSON.stringify(run(table),null,2));
