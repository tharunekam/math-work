/** Whole-plane affine and perfect-power coverage after recentering the exterior primes. */
import assert from "node:assert/strict";
import { pathToFileURL } from "node:url";
import { createHash } from "node:crypto";
import { readFileSync } from "node:fs";
import { certificate, outside, conditional, selectExtra, checkOrdinary, linePairs,
  inverse, ceilProduct, primary, scale, weightScale, least } from "./stripe_720_whole_plane.mjs";

function gcd(a,b) { while(b) [a,b]=[b,a%b]; return a; }
function liftedOrdinary(T,live,ordinary) {
  const groups=new Map(),cells=T*T;
  let count=0, liftCount=0;
  for(const [p,n,a,b,c] of ordinary) {
    const g=gcd(n,T),N=n/g;
    const q=primary.includes(N)?N:Math.sqrt(N);
    if(!primary.includes(q))continue;
    const lift=N!==q,A=a*(T/g)%q,B=b*(T/g)%q,f=inverse(B||A,q),dir=B?A*f%q:-1;
    if(!groups.has(q))groups.set(q,[]);
    groups.get(q).push([g,a,b,c,f,dir,lift]);
    if(lift)liftCount++;else count++;
  }
  for(const [q,rows] of groups) {
    const estim=rows.reduce((s,r)=>s+cells/r[0],0);
    assert(Number.isSafeInteger(estim));
    const hd=new Int32Array(cells),nx=new Int32Array(estim+1),codes=new Uint16Array(estim+1);
    const lim=q*(q+1);
    let pos=0;
    for(const [g,a,b,c,f,dir,lift] of rows)linePairs(T,g,a,b,c,(x,y,i)=>{
      if(!live[i])return;
      const raw=(c-a*x-b*y)/g,ph=((raw%q+q)%q)*f%q;
      pos++;nx[pos]=hd[i];hd[i]=pos;codes[pos]=(dir+1)*q+ph+(lift?lim:0);
    });
    const inv=Array.from({length:q},(_,j)=>j?inverse(j,q):0),seen=new Uint8Array(lim);
    const pair=new Uint16Array(q*q),touched=[],phases=[],ds=[],fs=[],old=[],lifted=[];
    function add(z) {
      if(seen[z])return;
      seen[z]=1;phases.push(z);ds.push(Math.floor(z/q)-1);fs.push(z%q);
    }
    function countPoints() {
      let hits=ds.length*q;
      for(let a=0;a<ds.length;a++)for(let b=0;b<a;b++) {
        if(ds[a]===ds[b])continue;
        let x,y;
        if(ds[a]<0){x=fs[a];y=(fs[b]-ds[b]*x)%q;}
        else if(ds[b]<0){x=fs[b];y=(fs[a]-ds[a]*x)%q;}
        else {x=(fs[a]-fs[b])*inv[(ds[a]-ds[b]+q)%q]%q;if(x<0)x+=q;y=(fs[a]-ds[a]*x)%q;}
        if(y<0)y+=q;
        const k=x*q+y;if(!pair[k])touched.push(k);pair[k]++;
      }
      for(const k of touched) {
        const n=(1+Math.sqrt(1+8*pair[k]))/2;
        assert(Number.isInteger(n));hits-=n-1;pair[k]=0;
      }
      touched.length=0;return hits;
    }
    for(let i=0;i<cells;i++) {
      if(!hd[i])continue;
      for(let j=hd[i];j;j=nx[j]){const v=codes[j];if(v>=lim)lifted.push(v-lim);else old.push(v);}
      for(const z of old)add(z);
      const x=countPoints();
      for(const z of lifted)add(z);
      const y=lifted.length?countPoints():x;
      assert(x<=y && y<=q*q);
      live[i]=ceilProduct(live[i],q**3-x*q-(y-x),q**3);
      for(const z of phases)seen[z]=0;
      phases.length=ds.length=fs.length=old.length=lifted.length=0;
    }
  }
  return [count,liftCount];
}
function prescribedRoots(ordinary,exterior) {
  function inv(a,n) {
    if(n===1n)return 0n;
    let x=a%n,y=n,u=1n,v=0n;
    while(y){const w=x/y;[x,y]=[y,x%y];[u,v]=[v,u-w*v];}
    if(x!==1n)throw Error("degree is not a unit");
    return (u%n+n)%n;
  }
  function modPow(a,n,p) {
    let z=1n;
    for(a%=p;n;n/=2n){if(n%2n)z=z*a%p;a=a*a%p;}
    return z;
  }
  const deg=[];let E=1n;
  for(let q=41;q<=2000;q+=2) {
    if(q===59) continue;
    let prime=true;
    for(let d=3;d*d<=q;d+=2)if(q%d===0){prime=false;break;}
    if(prime){deg.push(q);E*=BigInt(q);}
  }
  const records=[];
  function add(p,target,H,tag) {
    const m=(p-inv(target,p))%p;
    if(modPow(m,H,p)!==1n)throw Error("incorrect multiplier order");
    const x=modPow(m,inv(E,H),p);
    if(modPow(x,E%(p-1n),p)!==m)throw Error("incorrect root");
    records.push([Number(p),Number(x),Number(m),tag]);
  }
  for(const [pp,e,a,b,c,g]of ordinary){
    const p=BigInt(pp);
    add(p,modPow(BigInt(g),BigInt(c),p),2n*BigInt(e),0);
  }
  for(const [q,pp,d,h,A,B,c]of exterior) {
    const p=BigInt(pp),H=BigInt(h),Q=BigInt(q),a=modPow(2n,Q,p),b=modPow(3n,Q,p);
    let g=b;
    const f=primary.map(BigInt).filter(r=>H%r===0n);
    for(let i=0;i<h&&f.some(t=>modPow(g,H/t,p)===1n);i++)g=g*a%p;
    if(modPow(g,BigInt(A),p)!==a||modPow(g,BigInt(B),p)!==b)throw Error("incorrect low generator");
    const component=modPow(g,BigInt(c),p);
    const target=modPow(component,inv(Q,H),p);
    if(modPow(target,H,p)!==1n||modPow(target,Q,p)!==component)throw Error("recenter failure");
    add(p,target,2n*H,1);
  }
  records.sort((a,b)=>a[0]-b[0]);
  for(let i=1;i<records.length;i++)if(records[i][0]===records[i-1][0])throw Error("duplicate prime");
  return {degrees:deg,exponent:E.toString(),records};
}
function analyze(T,all,ordinary,usePowerGrids) {
  const coarse=ordinary.filter(r=>T%r[1]===0);
  const n=T*T, live=new Float64Array(n);
  let opening=0;
  for (let x=0; x<T; x++) for (let y=0; y<T; y++) {
    if (coarse.some(([,h,a,b,c])=>(a*x+b*y-c)%h===0)) continue;
    live[x*T+y]=scale;
    opening++;
  }
  const small=new Map(), large=new Map();
  let smallCount=0, largeCount=0;
  for (const [q,p,dir,h,a,b,c] of all) {
    if (T%h) continue;
    if (q<=certificate.small_degree_limit) {
      if (!small.has(q)) small.set(q,[]);
      small.get(q).push([h,a,b,c]);
      smallCount++;
    } else {
      const key=[h,a,b,c].join(",");
      large.set(key,(large.get(key)||0)+Math.floor(weightScale/(q+1)));
      largeCount++;
    }
  }
  for (let q=41; q<=2000; q+=2) {
    if (usePowerGrids && q!==59 && least[q]===q && !small.has(q)) small.set(q,[]);
  }
  for (const [q,rows] of small) {
    const active=new Uint16Array(n);
    for (const [h,a,b,c] of rows) linePairs(T,h,a,b,c,(x,y,i)=>active[i]++);
    for (let i=0; i<n; i++) {
      if (!live[i] || (!active[i] && !usePowerGrids)) continue;
      assert(active[i]<=q+1);
      live[i]=ceilProduct(live[i],q*q-1-active[i]*(q-1),q*q);
    }
  }
  const [ordinaryCount,liftCount]=liftedOrdinary(T,live,ordinary);
  const intermediate=live.reduce((a,b)=>a+b,0);
  assert(Number.isSafeInteger(intermediate));
  const masses=new Float64Array(n);
  for (const [key,w] of large) {
    const [h,a,b,c]=key.split(",").map(Number);
    linePairs(T,h,a,b,c,(x,y,i)=>{masses[i]+=w;});
  }
  const W=BigInt(weightScale), v=6n*W**3n;
  let total=0n;
  for (let i=0; i<n; i++) {
    if (!live[i]) continue;
    assert(Number.isSafeInteger(masses[i]));
    const s=BigInt(masses[i]);
    const den=v+6n*s*W**2n+3n*s*s*W+s**3n;
    total+=(BigInt(live[i])*v+den-1n)/den;
  }
  const denom=BigInt(n*scale), div=gcd(total,denom);
  return {
    T,base:coarse.length,opening,scale,small_pencil_groups:small.size,
    small_pencils:smallCount,ordinary_one_coordinate:ordinaryCount,ordinary_square_degree:liftCount,
    large_pencils:largeCount,large_phase_groups:large.size,
    intermediate_missed_numerator:intermediate,large_weight_scale:weightScale,
    missed_upper:`${total/div}/${denom/div}`,
    covered_lower:`${(denom-total)/div}/${denom/div}`
  };
}

const fact=JSON.parse(readFileSync(new URL("stripe-720-power-centers.json",import.meta.url),"utf8"));
checkOrdinary(fact.ordinary_rows,least,true);
export { liftedOrdinary, prescribedRoots };
if (process.argv[1] && pathToFileURL(process.argv[1]).href===import.meta.url) {
  const args=process.argv.slice(2);
  if (args[0]==="--roots") {
    assert.equal(args.length,2);
    const rows=JSON.parse(readFileSync(args[1],"utf8"));
    assert.equal(rows.length,fact.root_receipt.ordinary);
    const r=prescribedRoots(rows,outside.concat(conditional));
    assert.equal(r.degrees.length,fact.root_receipt.prime_degrees);
    assert.equal(r.exponent.length,fact.root_receipt.exponent_digits);
    assert.equal(createHash("sha256").update(r.exponent).digest("hex"),fact.root_receipt.exponent_sha256);
    const hash=createHash("sha256");
    for (const row of r.records) hash.update(row.join(" ")+"\n");
    assert.equal(r.records.length,fact.root_receipt.count);
    assert.equal(hash.digest("hex"),fact.root_receipt.records_sha256);
    console.log("Verified root, multiplier and local character at",r.records.length,"distinct primes.");
  } else {
    const usePowerGrids=!args.includes("--ordinary");
    const raw=args.find(v=>v!=="--ordinary"),T=raw===undefined?null:Number(raw);
    const receipts=usePowerGrids?fact.covered:fact.original_progression;
    if (T!==null) assert(receipts.some(r=>r.T===T));
    for (const saved of receipts) {
      if (T!==null && saved.T!==T) continue;
      const all=outside.concat(selectExtra(conditional,saved.T));
      const result=analyze(saved.T,all,fact.ordinary_rows,usePowerGrids);
      assert.deepEqual(result,saved);
      console.log("T =",saved.T,"whole-plane lower bound",saved.covered_lower);
    }
  }
}
