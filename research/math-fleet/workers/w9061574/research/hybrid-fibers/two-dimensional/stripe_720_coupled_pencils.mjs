/** Exact upper bound on the conditional survivor measure for nine prime coordinates. */
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { createHash } from "node:crypto";
import { outside, conditional, selectExtra, linePairs, inverse, ceilProduct,
  primary, least, oldPeriod, pow, primeLog } from "./stripe_720_whole_plane.mjs";
import { prescribedRoots } from "./stripe_720_power_centers.mjs";
import { expandedPlane, checkAdditionalTargets, fresh, ordinary, centers, multipliers,
  gcd, rosterDigest, file, checkNewWitnesses, originalExteriorMultipliers } from "./stripe_720_full_fresh2520.mjs";

function extraPrimaryRows(least,oldP,oldDirs) {
 const rows=[],Rs=[11,13,17,19,23,29,31,37,59];
 for(let p=5;p<least.length;p+=2){if(least[p]!==p||oldP.has(p))continue;let e=p-1,n=e;
  while(n>1){const s=least[n];while(n%s===0)n/=s;while(e%s===0&&pow(2,e/s,p)===1&&pow(3,e/s,p)===1)e/=s;}
  const h=gcd(e,2520),b=e/h,r=Rs.find(s=>b%s===0);
  if(!r)continue;const q=b/r;if(q<2||least[q]!==q||oldPeriod%BigInt(q)===0n)continue;
  const d=primeLog(pow(2,288*h*r%(p-1),p),pow(3,720*h*r%(p-1),p),q,p),key=q+','+d;
  if(oldDirs.has(key))continue;
  const a=pow(2,q,p),z=pow(3,q,p),H=h*r,fs=[2,3,5,7,r].filter(j=>H%j===0);
  let g=z;for(let j=0;j<H&&fs.some(s=>pow(g,H/s,p)===1);j++)g=g*a%p;
  let A=-1,C=-1,w=1;for(let i=0;i<H;i++){if(w===a)A=i;if(w===z)C=i;w=w*g%p;}
  if(A<0||C<0||w!==1)throw Error('joint generator');
  rows.push([q,p,d,h,r,A,C]);
 }
 return rows;
}

function chooseSplitPhases(raw,ordinary,D){
 const rows=[],used=new Set(),units=new Map(),parallel=new Map();
 const surviving=ordinary.filter(row=>D%row[1]===0),base=new Float64Array(D*D);
 for(let x=0;x<D;x++)for(let y=0;y<D;y++)if(!surviving.some(([,h,a,b,c])=>(a*x+b*y-c)%h===0))base[x*D+y]=1;
 const hist=new Map();
 function inv(a,n){if(n===1)return 0;let x=a%n,y=n,u=1,v=0;while(y){const t=Math.floor(x/y);[x,y]=[y,x%y];[u,v]=[v,u-t*v];}if(x!==1)throw Error('inverse');return (u%n+n)%n;}
 const list=raw.filter(z=>D%z[3]===0).sort((a,b)=>a[0]*a[3]*a[4]-b[0]*b[3]*b[4]||a[1]-b[1]);
 for(const [q,p,d,h,r,A,B]of list){
   const dk=q+','+d;if(used.has(dk))continue;used.add(dk);
   if(!units.has(h)){const us=[];for(let i=1;i<=h;i++)if(gcd(i,h)===1)us.push(i);units.set(h,us);}
   let key=Infinity,m=1;for(const u of units.get(h)){const k=(A%h*u%h)*h+B%h*u%h;if(k<key){key=k;m=u;}}
   const a=Math.floor(key/h),b=key%h,hk=[h,a,b].join('/');let score=hist.get(hk);
   if(!score){score=new Float64Array(h);for(let i=0;i<D;i++)for(let j=0;j<D;j++)score[(a*i+b*j)%h]+=base[i*D+j];hist.set(hk,score);}
   let ch=p%h;for(let j=0;j<h;j++)if(score[j]>score[ch])ch=j;score[ch]*=1-1/(q*r);
   const group=[r,h,a,b,ch].join('/');let load=parallel.get(group);
   if(!load){load=new Float64Array(r*r);parallel.set(group,load);}
   const a1=A%r,b1=B%r,bucket=new Float64Array(r);for(let i=0;i<r;i++)for(let j=0;j<r;j++)bucket[(a1*i+b1*j)%r]+=load[i*r+j];
   let cr=p%r;for(let j=0;j<r;j++)if(bucket[j]<bucket[cr])cr=j;
   const w=Math.floor(2**32/(q+1));for(let i=0;i<r;i++)for(let j=0;j<r;j++)if((a1*i+b1*j)%r===cr)load[i*r+j]+=w;
   const lo=ch*inv(m,h)%h,full=lo+h*((((cr-lo)*inv(h,r))%r+r)%r);
   rows.push([q,p,d,h,r,A,B,full]);
 }
 return rows.sort((a,b)=>a[1]-b[1]);
}

function primaryQuantiles(r,rows,D){
 const n=r*r,slots=D*D,table=new Float64Array(slots*n),groups=new Map(),Q=2**32,C=2**20;
 function canon(h,a,b,c){let best=Infinity,trip=null;for(let i=1;i<=h;i++)if(gcd(i,h)===1){const x=i*a%h,y=i*b%h,z=i*c%h,key=(x*h+y)*h+z;if(key<best){best=key;trip=[h,x,y,z];}}return trip;}
 for(const [q,p,d,h,prime,A,B,c]of rows)if(prime===r){
   const low=canon(h,A%h,B%h,c%h),key=low.join('/');if(!groups.has(key))groups.set(key,[low,new Float64Array(n)]);
   const w=groups.get(key)[1],aa=A%r,bb=B%r,cc=c%r;
   for(let i=0;i<r;i++)for(let j=0;j<r;j++)if((aa*i+bb*j)%r===cc)w[i*r+j]+=Math.floor(Q/(q+1));
 }
 for(const [low,a]of groups.values()){
   const nz=[];for(let k=0;k<n;k++)if(a[k])nz.push([k,a[k]]);
   linePairs(D,...low,(x,y,i)=>{const base=i*n;for(const [j,w]of nz)table[base+j]+=w;});
 }
 const pref=new Uint32Array(slots*(n+1)),cache=new Map(),W=BigInt(Q),N=2n*W**2n,scaled=BigInt(C)*N;
 for(let t=0;t<slots;t++){
   const values=table.subarray(t*n,(t+1)*n);values.sort();let sum=0;
   for(let k=0;k<n;k++){
     const w=values[k];let z=cache.get(w);
     if(z===undefined){const a=BigInt(w),den=N+2n*W*a+a*a;z=Number((scaled+den-1n)/den);cache.set(w,z);}
     sum+=z;assert(sum<=4294967295);pref[t*(n+1)+k+1]=sum;
   }
 }
 return {prefix:pref,scale:C,D};
}
function attenuate(old,M,q,i,T,Q){
 const dense=Q.D,coarse=(Math.floor(i/T)%dense)*dense+(i%T)%dense,n=q*q,S=Q.scale;
 const k=Math.floor(M/q),t=M%q,base=coarse*(n+1)+k;
 const value=Q.prefix[base]*q+(t===0?0:t*(Q.prefix[base+1]-Q.prefix[base]));
 assert(Number.isSafeInteger(value) && value<=q**3*S);
 const upper=Math.floor((value+q**3-1)/q**3);
 return ceilProduct(old,upper,S);
}

function slicedOrdinary(T,live,ordinary,quants) {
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
  for(const q of quants.keys())if(!groups.has(q))groups.set(q,[]);
  for(const [q,rows] of groups) {
    const quant=quants.get(q);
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
      if(!live[i] || (!hd[i] && !quant))continue;
      for(let j=hd[i];j;j=nx[j]){const v=codes[j];if(v>=lim)lifted.push(v-lim);else old.push(v);}
      for(const z of old)add(z);
      const x=countPoints();
      for(const z of lifted)add(z);
      const y=lifted.length?countPoints():x;
      assert(x<=y && y<=q*q);
      const available=q**3-x*q-(y-x);
      live[i]=quant?attenuate(live[i],available,q,i,T,quant):ceilProduct(live[i],available,q**3,q**3);
      for(const z of phases)seen[z]=0;
      phases.length=ds.length=fs.length=old.length=lifted.length=0;
    }
  }
  return [count,liftCount];
}

function auditOneQuantile(r,x,y,split,prefix,D) {
  const Q=2n**32n,S=2n**20n,top=2n*Q*Q,den=[];
  const weights=Array.from({length:r*r},()=>0n);
  for(const [q,p,d,h,j,a,b,c] of split) {
    if(j!==r || (a*x+b*y-c)%h!==0) continue;
    for(let u=0;u<r;u++)for(let v=0;v<r;v++)
      if((a*u+b*v-c)%r===0) weights[u*r+v]+=Q/BigInt(q+1);
  }
  for(const w of weights) {
    const bottom=top+2n*Q*w+w*w;
    den.push(Number((S*top+bottom-1n)/bottom));
  }
  den.sort((a,b)=>b-a);
  const start=(x*D+y)*(r*r+1);
  let sum=0;
  assert.equal(prefix[start],sum);
  for(let k=0;k<den.length;k++){
    sum+=den[k];
    assert.equal(prefix[start+k+1],sum);
  }
}
const pts=[11,13,17,19,23,29,31,37,59];
const packet=file("stripe-720-coupled-pencils.json");
const first=file("stripe-720-full-fresh2520.json");
const prev=outside.concat(conditional,fresh);
const oldP=new Set(prev.map(a=>a[1])),oldD=new Set(prev.map(a=>a[0]+","+a[2]));
const raw=extraPrimaryRows(least,oldP,oldD);
assert.equal(raw.length,packet.census);
const D=60,split=chooseSplitPhases(raw,ordinary,D),row=split.map(([q,p,d,h,r,A,B,c])=>[q,p,d,h*r,A,B,c]);
assert.equal(split.length,packet.secondary_primes);
assert.equal(rosterDigest(split),packet.characters_sha256);
const dk=new Set(oldD);
for(const [q,p,d,h,r] of split) {
  assert(!dk.has(q+","+d));dk.add(q+","+d);
  assert(D%h===0 && gcd(D,r)===1 && pts.includes(r));
}
const actual=checkAdditionalTargets(row,centers,primary);
assert.equal(rosterDigest(actual),packet.actual_targets_sha256);

const args=process.argv.slice(2);
if(args[0]==="--roots"){
  assert.equal(args.length,2);
  const orig=JSON.parse(readFileSync(args[1],"utf8"));
  assert.equal(orig.length,7735);
  assert.equal(rosterDigest([...orig].sort((a,b)=>a[0]-b[0])),first.ordinary_prefix_sha256);
  const extension=file("cell-4011-720-third-mod11.json").stages.slice(0,7).flatMap(s=>s.rows);
  assert.equal(rosterDigest(extension),first.ordinary_extension_sha256);
  orig.push(...file("stripe-720-cross-cell-134.json").rows,...extension);
  assert.equal(orig.length,packet.roots.ordinary);
  checkNewWitnesses(packet.new_witnesses,orig,prev,row,actual,centers);
  const earlier=originalExteriorMultipliers(outside,conditional,file("stripe-720-conditional-pencils.json"),centers);
  assert.equal(rosterDigest(earlier),first.previous_exterior_multipliers_sha256);
  earlier.push(...multipliers.map(([p,m])=>[p,m]));
  assert.equal(earlier.length,109768);
  for(const [k,l] of packet.new_witnesses)for(const [p,m] of earlier){
    const v=pow(2,k,p)*pow(3,l,p)%p;
    assert.notEqual((m*v+1)%p,0);
  }
  const all=prev.concat(row),root=prescribedRoots(orig,all);
  assert.equal(all.length,packet.roots.exterior);
  assert.equal(root.degrees.length,packet.roots.prime_degrees);
  assert.equal(root.exponent.length,packet.roots.exponent_digits);
  assert.equal(createHash("sha256").update(root.exponent).digest("hex"),packet.roots.exponent_sha256);
  assert.equal(root.records.length,packet.roots.count);
  assert.equal(rosterDigest(root.records),packet.roots.records_sha256);
  console.log("Verified",orig.length,"ordinary primes,",all.length,"exterior primes, and",root.records.length,"centered roots.");
} else {
  const grids=args.includes("--powers"),arg=args.find(a=>a!=="--powers"),T=arg===undefined?2520:Number(arg);
  const saved=packet.covered.find(a=>a.T===T && a.grids===grids);
  assert(saved);
  const quants=new Map();
  for(const r of pts){
    const quant=primaryQuantiles(r,split,D);
    for(const [j,x,y,n] of packet.raw_quantile_checks)if(j===r){
      assert.equal(n,r*r);
      auditOneQuantile(r,x,y,split,quant.prefix,D);
    }
    quants.set(r,quant);
  }
  const all=outside.concat(selectExtra(conditional,T),fresh);
  const result=expandedPlane(T,all,ordinary,grids,(T,live,o)=>slicedOrdinary(T,live,o,quants));
  assert.deepEqual(result,saved);
  console.log("T =",T,"power grids",grids,"full-plane lower bound",saved.covered_lower);
}
