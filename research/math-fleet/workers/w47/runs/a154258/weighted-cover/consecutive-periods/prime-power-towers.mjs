// Exact nine-cell certificate for all small odd normalized prime-power towers.
// Run with node prime-power-towers.mjs. All costs use an upward-rounded 2^-72 scale.
const SCALE=1n<<72n;
const up=(n,d)=>(n+d-1n)/d;
const logfloor=n=>BigInt(n.toString(2).length-1);
function floorCube(n){let r=1n<<((logfloor(n)+3n)/3n);for(;;){const t=(2n*r+n/(r*r))/3n;if(t>=r)return r;r=t}}
function charge(Q,p){const geometry=up(10n*SCALE,Q*floorCube(Q)),characteristic=up(48n*SCALE,p),linear=up(2n*SCALE,Q);return linear<(geometry>characteristic?geometry:characteristic)?linear:(geometry>characteristic?geometry:characteristic)}
function lucas(n){function fib(k){if(k===0)return [0n,1n];const [a,b]=fib(Math.floor(k/2));const c=a*(2n*b-a),d=a*a+b*b;return k%2?[d,c+d]:[c,d]}const [f,g]=fib(n);return 2n*g-f}
function candidates(q,m){const L=lucas(q);let rem=m===1?L:L*L+3n;const picked=[];for(let i=1;i<=100000;i++){const p=BigInt(2*m*q*i+1);if(rem%p)continue;let k=0;while(rem%p===0n){rem/=p;k++}picked.push([p,k]);}const cutoff=BigInt(2*m*q*100000+1),slots=logfloor(rem)/logfloor(cutoff);return {picked,cutoff,slots,rem}}
function peaks(Q,p){const f=[0n,1n];for(let i=2;i<6*Q;i++)f.push((f[i-1]+f[i-2])%p);const out=[];for(let a=0;a<3;a++)for(let b=0;b<3;b++){const h=new Map;let peak=0;const ys=Array.from({length:Q},(_,k)=>f[2*b+6*k]**2n%p);for(let i=0;i<Q;i++){const x=f[2*a+6*i];for(const y of ys){const z=x+y<p?x+y:x+y-p,v=(h.get(z)||0)+1;h.set(z,v);if(v>peak)peak=v}}out.push(peak)}return out}
function tower(q){let Q=1n;const totals=Array(9).fill(SCALE/1000n+1n),layers=[];
 for(let j=1;j<=18;j++){
  Q*=BigInt(q);const layer=Array(9).fill(0n),caps=[];
  if(Q<=3125n){
    for(const m of [1,3]){
      const row=candidates(Number(Q),m);
      for(const [p] of row.picked){
        const vals=Q<=125n?peaks(Number(Q),p).map(x=>up(BigInt(x)*SCALE,Q*Q)):Array(9).fill(charge(Q,p));
        vals.forEach((x,i)=>layer[i]+=x)
      }
      const left=row.slots*charge(Q,row.cutoff);for(let i=0;i<9;i++)layer[i]+=left;
      caps.push({m,trial_bound:String(row.cutoff),divisors:row.picked.map(([x,e])=>[String(x),e]),residual:String(row.rem),unknown_count:String(row.slots)});
    }
  }else{
     const K=(10n+21n*Q)/(10n*logfloor(2n*Q+1n));
     const geom=up(10n*K*SCALE,Q*floorCube(Q));
     const char=up((64n+11n*(1n+logfloor(Q)))*SCALE,Q);
     const lin=up(2n*K*SCALE,Q);
     layer.fill(lin<geom+char?lin:geom+char)
  }
  layer.forEach((v,i)=>totals[i]+=v);layers.push({j,Q:String(Q),upper_units:layer.map(String),trial:caps});
 }
 if(totals.some(v=>5n*v>=4n*SCALE))throw Error('tower bound: '+q);
 return {q,upper_nine:totals.map(String),layers}
}
function run(){const primes=[5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61];return {scale:String(SCALE),tail_after_j18:"1/1000",small_towers:primes.map(tower)}}

console.log(JSON.stringify(run(),null,2));
