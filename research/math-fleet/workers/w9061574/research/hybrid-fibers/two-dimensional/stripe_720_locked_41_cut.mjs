import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
const packet=JSON.parse(readFileSync(new URL("stripe-720-locked-41.json",import.meta.url),"utf8"));
const q=packet.high_prime,H0=packet.base_step,bound=packet.prime_bound,Q=1n<<64n;
assert(q===41&&H0===1801800&&bound===90000000&&Number.isSafeInteger((bound-1)**2));
const roster=allHighSuppliers(q,bound);
assert.equal(roster.length,packet.eligible);
assert.deepEqual(roster.filter(r=>r[4]).map(r=>r[0]),packet.exceptional);
assert.equal(packet.exceptional.length,1);
const directions=new Map;
for(const [p,h,d,v] of roster){
  if(!directions.has(d))directions.set(d,[]);
  directions.get(d).push([p,h*v,d,1]);
}
function pow(a,e,p){let x=1;for(;e;e=Math.floor(e/2)){if(e%2)x=x*a%p;a=a*a%p;}return x;}
assert.deepEqual(packet.negative.map(c=>c.multiple),Array.from({length:13},(_,i)=>i+1));
for(const cut of packet.negative) {
  const H=q*H0*cut.multiple,initial=directions.get(cut.direction),result=scalarPeel(H,initial);
  assert.equal(initial.length,cut.before);
  assert.deepEqual(result.log.map(r=>r[1]),cut.peeled);
  assert.deepEqual(result.rows.map(r=>[r[0],r[3]]),cut.remaining);
  let ub=result.rows.reduce((a,r)=>a+(Q+BigInt(r[3])-1n)/BigInt(r[3]),0n);
  if(cut.multiple===7){
    assert.equal(cut.direction,7);
    const mod2=result.rows.map(([p,e,d,n])=>[p,n,pow(2,e/2,p)===1?0:1,pow(3,e/2,p)===1?0:1]);
    assert.deepEqual(mod2,[[432961,4,1,1],[1574401,16,1,1],[8954401,2,1,0],[17357761,4,0,1]]);
    ub=Q*25n/32n;
  }
  assert.equal(String(ub),cut.units);assert(ub<Q);
}
console.log("All",roster.length,"q=41 suppliers through",bound,"checked; 13 candidate steps excluded.");
function allHighSuppliers(q,B){
 const K=Math.floor((B-1)/q),sp=new Uint32Array(K+1);for(let p=2;p<=K;p++)if(!sp[p]){sp[p]=p;for(let j=p*p;j<=K;j+=p)if(!sp[j])sp[j]=p;}
 const composite=new Uint8Array(K+1);
 function inv(a,n){let x=a%n,y=n,u=1,v=0;while(y){let k=Math.floor(x/y);[x,y]=[y,x%y];[u,v]=[v,u-k*v];}return(u%n+n)%n;}
 for(let p=2;p*p<=B;p++){if(sp[p]!==p||p===q)continue;let j=(p-inv(q,p))%p;if(q*j+1===p)j+=p;for(;j<=K;j+=p)composite[j]=1;}
 function pow(a,e,p){let v=1;for(;e;e=Math.floor(e/2)){if(e%2)v=v*a%p;a=a*a%p;}return v;}
 let rows=[];for(let j=2;j<=K;j+=2){const p=q*j+1;if(composite[j])continue;let e=p-1;let fs=[q];for(let n=j;n>1;){const r=sp[n];if(r!==q)fs.push(r);while(n%r===0)n/=r;}
 for(const r of fs)while(e%r===0&&pow(2,e/r,p)===1&&pow(3,e/r,p)===1)e/=r;
 if(e%q)continue;let h=e,high=1;while(h%q===0){h/=q;high*=q;}const full=e/q;
 const x=pow(2,full,p),y=pow(3,full,p);let d=-1;if(x!==1){let t=1;for(d=0;d<q;d++){if(t===y)break;t=t*x%p;}if(d===q)throw Error('d');}

 rows.push([p,h,d,high,+((p-1)/high%q===0)]);}return rows;}
function scalarPeel(H,ar){const gcd=(a,b)=>b?gcd(b,a%b):a;let rows=ar.map(r=>{let n=r[1]/gcd(r[1],H),f=[],z=n;for(let d=2;d*d<=z;d++)if(z%d===0){f.push(d);while(z%d===0)z/=d;}if(z>1)f.push(z);return [r[0],r[1],r[2],n,f,r[3]];});let log=[];while(1){const count={};for(const r of rows)for(const q of r[4])count[q]=(count[q]??0)+1;const peeled=Object.keys(count).map(Number).filter(q=>count[q]<q);if(!peeled.length)break;const ss=new Set(peeled);const old=rows.length;rows=rows.filter(r=>!r[4].some(q=>ss.has(q)));log.push([peeled,old-rows.length]);}return {rows,log};}
