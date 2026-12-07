/** Replay the period-2520 two-dimensional prime extension. */
import { pathToFileURL } from "node:url";
import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { readFileSync } from "node:fs";
import { outside, conditional, selectExtra, linePairs, ceilProduct, scale, weightScale,
  least, oldPeriod, pow, primeLog } from "./stripe_720_whole_plane.mjs";
import { liftedOrdinary, prescribedRoots } from "./stripe_720_power_centers.mjs";

const file = name => JSON.parse(readFileSync(new URL(name,import.meta.url),"utf8"));
function gcd(a,b) {
  while (b) [a,b]=[b,a%b];
  return a;
}
function rosterDigest(rows) {
  const digest=createHash("sha256");
  for (const row of rows) digest.update(row.join(" ")+"\n");
  return digest.digest("hex");
}
function freshRows(assigned,least,T) {
  const rows=[];
  for (let p=5; p<least.length; p+=2) {
    if (least[p]!==p || assigned.has(p)) continue;
    let n=p-1, order=n;
    while (n>1) {
      const r=least[n];
      while (n%r===0) n/=r;
      while (order%r===0 && pow(2,order/r,p)===1 && pow(3,order/r,p)===1) order/=r;
    }
    const h=gcd(order,T),q=order/h;
    if (q<2 || least[q]!==q || oldPeriod%BigInt(q)===0n) continue;
    const d=primeLog(pow(2,288*h%(p-1),p),pow(3,720*h%(p-1),p),q,p);
    const a=pow(2,q,p), b=pow(3,q,p);
    const factors=[2,3,5,7].filter(r=>h%r===0);
    let g=b;
    for (let i=0; i<h && factors.some(r=>pow(g,h/r,p)===1); i++) g=g*a%p;
    let A=-1,B=-1,w=1;
    for (let i=0; i<h; i++) {
      if (w===a) A=i;
      if (w===b) B=i;
      w=w*g%p;
    }
    assert(A>=0 && B>=0 && w===1);
    rows.push([q,p,d,h,A,B]);
  }
  return rows;
}
function chooseGlobalPhases(fresh,ordinary,T=2520) {
 const simple=ordinary.filter(r=>T%r[1]===0),n=T*T,live=new Uint8Array(n);
 for(let x=0;x<T;x++)for(let y=0;y<T;y++)
   if(!simple.some(([,h,a,b,c])=>(a*x+b*y-c)%h===0))live[x*T+y]=1;
 const lowOf=new Map(),grids=new Map(),hist=new Map(),rows=[];
 for(const [q,p,d,h,a,b] of fresh) {
   if(!lowOf.has(h)) {
     let low=Math.min(120,h);
     while(h%low)low--;
     lowOf.set(h,low);
   }
   const low=lowOf.get(h);
   if(!grids.has(low)) {
     const grid=new Uint32Array(low*low);
     for(let x=0;x<T;x++)for(let y=0;y<T;y++)if(live[x*T+y])grid[(x%low)*low+y%low]++;
     grids.set(low,grid);
   }
   const A=a%low,B=b%low,key=[low,A,B].join("/");
   if(!hist.has(key)) {
     const grid=grids.get(low),w=new Float64Array(low);
     for(let x=0;x<low;x++)for(let y=0;y<low;y++)w[(A*x+B*y)%low]+=grid[x*low+y];
     hist.set(key,w);
   }
   const w=hist.get(key);
   let start=(p+q+d+1)%low,best=start;
   for(let j=1;j<low;j++){const k=(start+j)%low;if(w[k]>w[best])best=k;}
   w[best]*=1-low/(h*q);
   const c=best+low*((Math.imul(p|0,2654435761)>>>0)%(h/low));
   rows.push([q,p,d,h,a,b,c]);
 }
 return rows;
}
function checkAdditionalTargets(rows,centers,basePrimes=[2,3,5,7]) {
  function unitInv(a,m){
    if(m===1)return 0;
    let x=a%m,y=m,u=1,v=0;
    while(y){const k=Math.floor(x/y);[x,y]=[y,x%y];[u,v]=[v,u-k*v];}
    if(x!==1)throw Error("missing modular inverse");
    return (u%m+m)%m;
  }
  const ordered=[];
  for(const [q,p,d,h,A,B,c] of rows) {
    const a=pow(2,q,p),b=pow(3,q,p),fs=basePrimes.filter(r=>h%r===0);
    let g=b;
    for(let j=0;j<h&&fs.some(r=>pow(g,h/r,p)===1);j++)g=g*a%p;
    if(pow(g,A,p)!==a||pow(g,B,p)!==b)throw Error("wrong low coordinates");
    const low=pow(pow(g,c,p),unitInv(q,h),p);
    const [s,t]=centers[q]||[0,0],k0=267+288*s,l0=720*t;
    const base=pow(2,k0%(p-1),p)*pow(3,l0%(p-1),p)%p;
    const invh=unitInv(h,q),high=pow(base,h*invh%(p-1),p);
    const target=low*high%p,m=p-pow(target,p-2,p),centered=p-pow(low,p-2,p);
    if(pow(low,h,p)!==1||pow(high,q,p)!==1)throw Error("incorrect component");
    const step=gcd(B,h),x=step===1?0:c*unitInv(A,step)%step;
    const y=((c-A*x)/step*unitInv(B/step,h/step)%(h/step)+(h/step))%(h/step);
    if((A*x+B*y-c)%h!==0)throw Error("low lift failure");
    const U=x+h*((((k0-x)%q)*invh%q+q)%q),V=y+h*((((l0-y)%q)*invh%q+q)%q);
    const den=pow(2,U%(p-1),p)*pow(3,V%(p-1),p)%p;
    if((m*den+1)%p!==0)throw Error("actual hit fails");
    const P=x+h*(((-x%q)*invh%q+q)%q),R=y+h*(((-y%q)*invh%q+q)%q);
    const dd=pow(2,P%(p-1),p)*pow(3,R%(p-1),p)%p;
    if((centered*dd+1)%p!==0)throw Error("actual centered hit fails");
    ordered.push([p,m,centered]);
  }
  return ordered;
}
function expandedPlane(T, all, ordinary, grids, applyOrdinary=liftedOrdinary) {
  const n=T*T, simple=ordinary.filter(r=>T%r[1]===0), live=new Float64Array(n);
  let opening=0;
  for(let x=0;x<T;x++)for(let y=0;y<T;y++) {
    if(simple.some(([,h,a,b,c])=>(a*x+b*y-c)%h===0))continue;
    live[x*T+y]=scale;opening++;
  }
  const dirs=new Map();
  for(const r of all) {
    if(T%r[3])continue;
    const key=r[0]+","+r[2];if(!dirs.has(key))dirs.set(key,[]);
    dirs.get(key).push(r);
  }
  const small=new Map(),large=new Map(),multi=[],stamp=new Uint32Array(n);
  let nonce=0;
  for(const rows of dirs.values()){
    const q=rows[0][0];
    if(q<=2000){
      if(!small.has(q))small.set(q,[]);
      small.get(q).push(rows);
    }else if(rows.length===1) {
      const key=rows[0].slice(3).join(",");
      large.set(key,(large.get(key)||0)+Math.floor(weightScale/(q+1)));
    }else multi.push(rows);
  }
  for(let q=41;q<=2000;q+=2)if(grids&&least[q]===q&&q!==59&&!small.has(q))small.set(q,[]);
  function visitDirection(rows,f){
    if(rows.length===1){
      const [q,p,d,h,a,b,c]=rows[0];linePairs(T,h,a,b,c,(x,y,i)=>f(i));return;
    }
    const token=++nonce;
    for(const [q,p,d,h,a,b,c]of rows)linePairs(T,h,a,b,c,(x,y,i)=>{
      if(stamp[i]!==token){stamp[i]=token;f(i);}
    });
  }
  for(const [q,groups]of small){
    const active=new Uint16Array(n);
    for(const rs of groups)visitDirection(rs,i=>active[i]++);
    for(let i=0;i<n;i++){
      if(!live[i]||(!active[i]&&!grids))continue;
      assert(active[i]<=q+1);
      live[i]=ceilProduct(live[i],q*q-1-active[i]*(q-1),q*q);
    }
  }
  const [one,square]=applyOrdinary(T,live,ordinary),mid=live.reduce((s,v)=>s+v,0);
  assert(Number.isSafeInteger(mid));
  const masses=new Float64Array(n);
  for(const [key,amount]of large){const [h,a,b,c]=key.split(",").map(Number);linePairs(T,h,a,b,c,(x,y,i)=>{masses[i]+=amount;});}
  for(const rs of multi){const w=Math.floor(weightScale/(rs[0][0]+1));visitDirection(rs,i=>masses[i]+=w);}
  const W=BigInt(weightScale),v=6n*W**3n;let total=0n;
  for(let i=0;i<n;i++)if(live[i]){
    assert(Number.isSafeInteger(masses[i]));const b=BigInt(masses[i]),D=v+6n*b*W**2n+3n*b*b*W+b**3n;
    total+=(BigInt(live[i])*v+D-1n)/D;
  }
  const den=BigInt(n*scale),g=gcd(total,den);
  return {T,grids,base:simple.length,opening,directions:dirs.size,doubled:[...dirs.values()].filter(v=>v.length>1).length,
    one,square,small_coordinate_count:small.size,large_signatures:large.size,large_multiple_directions:multi.length,
    intermediate_missed_numerator:mid,missed_upper:(total/g)+"/"+(den/g),covered_lower:((den-total)/g)+"/"+(den/g)};
}
function originalExteriorMultipliers(canonical,extra,config,centers) {
  const rows=[];
  function add(p,U,V) {
    const target=pow(2,(267+288*U)%(p-1),p)*pow(3,720*V%(p-1),p)%p;
    rows.push([p,p-pow(target,p-2,p)]);
  }
  for (const [q,p] of canonical) {
    const [s,t]=centers[q]||[0,0];
    add(p,s,t);
  }
  for (const [i,[q,p]] of extra.entries()) {
    const [s,t]=centers[q]||[0,0];
    const [k,l]=config.old_cells[config.phase_choices.charCodeAt(i)-65];
    const u=(k-267)/288,v=l/720;
    let U=s,V=t;
    while ((U-u)%15!==0) U+=q;
    while ((V-v)%6!==0) V+=q;
    add(p,U,V);
  }
  return rows.sort((a,b)=>a[0]-b[0]);
}

function checkNewWitnesses(witnesses,ordinary,oldExterior,fresh,multipliers,centers) {
  const newByPrime=new Map(fresh.map(r=>[r[1],r]));
  const target=new Map(multipliers.map(r=>[r[0],r]));
  function hit(row,k,l) {
    const [q,p,d,h,a,b,c]=row;
    if ((a*k+b*l-c)%h!==0) return false;
    const [s,t]=centers[q]||[0,0];
    const K=267+288*s,L=720*t;
    const high=d===-1 ? l-L : 720*(k-K)+288*d*(l-L);
    assert(Number.isSafeInteger(high));
    return high%q===0;
  }
  for (const [k,l,p,m,centered] of witnesses) {
    assert(k>0 && l>0 && gcd(k,l)===1);
    assert(!ordinary.some(([,n,a,b,c])=>(a*k+b*l-c)%n===0));
    assert(!oldExterior.some(r=>hit(r,k,l)));
    assert(hit(newByPrime.get(p),k,l));
    assert.deepEqual(target.get(p),[p,m,centered]);
    const value=pow(2,k,p)*pow(3,l,p)%p;
    assert.equal((m*value+1)%p,0);
  }
}

const packet=file("stripe-720-full-fresh2520.json");
const ordinary=file("stripe-720-power-centers.json").ordinary_rows;
const held=new Set(outside.concat(conditional).map(r=>r[1]));
assert.equal(held.size,84202);
const candidates=freshRows(held,least,2520);
const fresh=chooseGlobalPhases(candidates,ordinary,2520);
assert.equal(fresh.length,packet.fresh_primes);
assert.equal(rosterDigest(fresh),packet.characters_sha256);
const centers=file("stripe-720-common-pencils.json").nonzero_centers;
const multipliers=checkAdditionalTargets(fresh,centers);
assert.equal(rosterDigest(multipliers),packet.multiplier_sha256);
export { expandedPlane, checkAdditionalTargets, candidates, fresh, ordinary, centers, multipliers, gcd, rosterDigest, file, checkNewWitnesses, originalExteriorMultipliers };
if (process.argv[1] && pathToFileURL(process.argv[1]).href===import.meta.url) {
const args=process.argv.slice(2);
if (args[0]==="--roots") {
  assert.equal(args.length,2);
  const rows=JSON.parse(readFileSync(args[1],"utf8"));
  assert.equal(rows.length,7735);
  assert.equal(rosterDigest([...rows].sort((a,b)=>a[0]-b[0])),packet.ordinary_prefix_sha256);
  const stages=file("cell-4011-720-third-mod11.json").stages.slice(0,7);
  const extension=stages.flatMap(s=>s.rows);
  assert.equal(rosterDigest(extension),packet.ordinary_extension_sha256);
  rows.push(...file("stripe-720-cross-cell-134.json").rows,...extension);
  assert.equal(rows.length,packet.roots.ordinary);
  checkNewWitnesses(packet.new_witnesses,rows,outside.concat(conditional),fresh,multipliers,centers);
  const former=originalExteriorMultipliers(outside,conditional,file("stripe-720-conditional-pencils.json"),centers);
  assert.equal(rosterDigest(former),packet.previous_exterior_multipliers_sha256);
  for (const [k,l] of packet.new_witnesses) for (const [p,m] of former) {
    const power=pow(2,k,p)*pow(3,l,p)%p;
    assert.notEqual((m*power+1)%p,0);
  }
  const all=outside.concat(conditional,fresh);
  assert.equal(all.length,packet.roots.exterior);
  const root=prescribedRoots(rows,all);
  assert.equal(root.degrees.length,packet.roots.prime_degrees);
  assert.equal(createHash("sha256").update(root.exponent).digest("hex"),packet.roots.exponent_sha256);
  assert.equal(root.records.length,packet.roots.count);
  assert.equal(rosterDigest(root.records),packet.roots.records_sha256);
  console.log("Verified",root.records.length,"distinct centered multiplier and degree-E root prescriptions.");
} else {
  const grids=args.includes("--powers");
  const arg=args.find(a=>a!=="--powers");
  const period=arg===undefined?2520:Number(arg);
  const saved=packet.covered.find(r=>r.T===period && r.grids===grids);
  assert(saved);
  const all=outside.concat(selectExtra(conditional,period),fresh);
  const result=expandedPlane(period,all,ordinary,grids);
  assert.deepEqual(result,saved);
  console.log("T =",period,"power grids",grids,"full-plane lower bound",saved.covered_lower);
}
}
