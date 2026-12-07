// Recheck every carrier entailment and the older compatibility of every donor.
// Run from a Git checkout containing the pinned objects:
//   node <path>/verify-97726.mjs
import { execFileSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { inflateSync } from 'node:zlib';

const root = 'research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/unique-native-gluing/forest-native';
const source = 'research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/short-domain/direction-33-native/aperiodic-optional/class-expansion/primary1660-support24/fourth/pair19-24/next-required';
const proof = 'fdaddf258cfb54be91e63e3011de863c5d323d0c';
function read(ref, path) {
  return JSON.parse(execFileSync('git', ['show', ref + ':' + path], {maxBuffer:16*1024*1024}));
}
function hash(data) { return createHash('sha256').update(data).digest('hex'); }
function check(value, message) { if (!value) throw Error(message); }
function inflate(s,n) {
  const b = Uint8Array.from(inflateSync(Buffer.from(s, 'base64')));
  check(b.length === n, 'inflated size'); return b;
}
function reader(base64) {
  const buf = Buffer.from(base64, 'base64'); let at = 0;
  return { uint() { let n=0, shift=0; for (;;) {
      check(at < buf.length && shift < 35, 'unsigned LEB128');
      const b=buf[at++]; n+=(b&127)*2**shift; if(b<128)return n; shift+=7;
  } }, ended(){return at===buf.length;}, raw:buf };
}
function roster(o, dictionary) {
  const r=reader(o.packed_base64); let dict=null;
  if(dictionary){dict=[];let n=r.uint(),x=0;while(n--)dict.push(x+=r.uint());}
  let prev=[], out=[];while(!r.ended()){
    const prefix=r.uint(),count=r.uint();check(prefix<=prev.length,'prefix');
    const row=prev.slice(0,prefix);let n=row.at(-1)||0;
    for(let i=0;i<count;i++)row.push(n+=r.uint());prev=row;
    out.push(dict?row.map(k=>dict[k]):row);
  }const tsv=out.map(c=>[c.length,...c].join(' ')+'\n').join('');
  check(hash(tsv)===(o.canonical_TSV_sha256||o.new_TSV_sha256),'clause hash');return out;
}
const prior=roster(read('4cd385ab4247ccf84e1a5aa31b4d7907821d7d59',root+'/canonical-73237.json'),true);
const older2784=roster(read('c68cd83aa004e209e97a8b937f87691e2a159d8e',source+'/canonical-2784-clauses.json'),false);
const extra=[[245712,668149,1629373,1797714,3164589],[668149,1979235,3164589],[246581,1651185,3164589]];
const earlier=read('2c8f2dee745a27fab480b96e4d31feda08aebe50',root+'/carrier-9735/canonical-320158.json');
const prev=reader(earlier.packed_base64), pairs=[];let a=0;
while(!prev.ended()){a+=prev.uint();let count=prev.uint(),b=0;while(count--)pairs.push([a,b+=prev.uint()]);}
function pairDigest(records){const b=Buffer.alloc(8*records.length);records.forEach(([u,v],i)=>{b.writeUInt32LE(u,i*8);b.writeUInt32LE(v,i*8+4)});return hash(b);}
check(pairDigest(pairs)===earlier.raw_le_u32_pairs_sha256,'previous pair hash');

function nativeLedger(inf,j){const b=inf(j.grouped_zlib_base64,j.grouped_bytes),d=new DataView(b.buffer);let p=0;const u=()=>b[p++],h=()=>{let v=d.getUint16(p,true);p+=2;return v;},w=()=>{let v=d.getUint32(p,true);p+=4;return v;};let neg=new Uint16Array(2187);for(let i=1;i<2187;i++)neg[i]=(3-i%3)%3+3*neg[i/3|0];let groups=[];for(let s=0;s<36;s++){if(u()!==s)throw Error('support');let ng=h(),rows=[];for(let k=0;k<ng;k++){let axes=Array.from({length:13},h),nr=h();for(let i=0;i<nr;i++){let id=h(),v=[0,...Array.from({length:3},()=>{let x=u();return (x&16?neg[axes[x&15]]:axes[x&15]);})],mask=w();let signs=axes.map((a,i)=>[a,v[(mask>>>(2*i))&3]]);let cells=[];for(let t of v.slice(1)){let a=Math.min(...signs.filter(q=>q[1]===t).map(q=>q[0]));cells.push(a*2187+t);}for(let [a,t] of signs)if(!t)cells.push(2187*a);if(cells.length!==7)throw Error('row width');rows.push({s,id,signs,cells});}}rows.sort((a,b)=>a.id-b.id);if(rows.length!==j.support_counts[s])throw Error('wrong population');groups.push(rows);}if(p!==b.length)throw Error('input suffix');return groups;}

function independentConsequences(g,cn,z,mask,oldClauses,oldBinary){
 const N=2187,base=new Set([2187]),marks=[];for(let group of g){const necessary=group[0].cells.filter(k=>group.every(r=>r.cells.includes(k)));if(necessary.length!==1)throw Error('original line');base.add(necessary[0]);}
 const rows=g.flat().filter(r=>r.s!==19||![2815,4225].includes(r.id)),ix=new Map,car=new Map;let neg=new Uint16Array(N);for(let n=1;n<N;n++)neg[n]=3*neg[n/3|0]+(3-n%3)%3;let add=(x,y)=>{let out=0;for(let p of [1,3,9,27,81,243,729])out+=p*((Math.floor(x/p)+Math.floor(y/p))%3);return out;},rep=x=>Math.min(x,neg[x]),orbit=(x,t)=>t?[x,rep(add(x,t)),rep(add(x,neg[t]))]:[x];function hashkey(s,i){return s*8192+i;}
 function physical(k){let t=k%N,d=(k-t)/N;return {k,t,d,axes:orbit(d,t),hole:t?rep(t):null};}let staticAssign=new Map,staticHoles=new Set,staticShorts=new Set,markCount=new Map;for(let k of base){let p=physical(k);if(p.t){staticHoles.add(p.hole);let rel=new Set([...p.axes,p.hole]);marks.push(rel);for(let a of rel)markCount.set(a,(markCount.get(a)||0)+1);}else staticShorts.add(p.d);for(let a of p.axes)staticAssign.set(a,p.t);}if(marks.length!==36||markCount.size!==144||Math.max(...markCount.values())!==1)throw Error('marked disjointness');
 for(let r of rows){ix.set(hashkey(r.s,r.id),r);r.keys=new Set(r.cells.filter(k=>!base.has(k)));r.long=new Set(r.signs.filter(x=>x[1]).map(x=>x[0]));r.zero=new Set(r.signs.filter(x=>!x[1]).map(x=>x[0]));r.axis=new Set(r.signs.map(x=>x[0]));for(let v of r.keys){if(v%N===0)continue;let obj=physical(v),m=marks[r.s];if(![...obj.axes,obj.hole].some(d=>m.has(d)))throw Error('no forced native carrier');if(!car.has(v))car.set(v,[]);car.get(v).push(r);}}
 if(rows.length!==59959)throw Error('wrong domain');
 let memo=new Map;function entails(a,v){if(a===v)return true;if(!car.has(a))return false;let k=a*5000000+v;if(!memo.has(k))memo.set(k,car.get(a).every(r=>r.keys.has(v)));return memo.get(k);}
 let freq=new Map;for(let c of oldClauses)for(let x of c)freq.set(x,1+(freq.get(x)||0));let posting=new Map;for(let c of oldClauses){let x=c.reduce((a,b)=>freq.get(a)<freq.get(b)?a:b);if(!posting.has(x))posting.set(x,[]);posting.get(x).push(c);}
 let pairIndex=new Set(oldBinary.map(z=>z[0]*5000000+z[1])); let geo=new Map;function info(k){if(!geo.has(k))geo.set(k,physical(k));return geo.get(k);}
 function previousOK(vals){for(let a of vals)for(let b of vals)if(a<b&&pairIndex.has(a*5000000+b))return false; for(let a of vals)for(let c of posting.get(a)||[])if(c.every(x=>vals.has(x)))return false;
 const shorts=new Set(staticShorts),holes=new Set(staticHoles),assign=new Map;for(let a of vals){if((mask[a>>3]>>(a&7))&1)return false;let p=info(a);if(p.t){if(holes.has(p.hole))return false;holes.add(p.hole);}else shorts.add(p.d);
 for(let d of p.axes){if((staticAssign.has(d)&&staticAssign.get(d)!==p.t)||(assign.has(d)&&assign.get(d)!==p.t))return false;assign.set(d,p.t);}}
 for(let d of shorts)if(holes.has(d))return false;
 const ss=[...shorts];for(let i=0;i<ss.length;i++)for(let j=0;j<i;j++)if(shorts.has(rep(add(ss[i],ss[j])))||shorts.has(rep(add(ss[i],neg[ss[j]]))))return false;return true;}
 let roots=new Set,donors=0,both=0,one=0,checks=0,used=new Set,oldPairCache=new Map;
 for(let [a,b,j,x,y]of z){if(a>=b||roots.has(a*5000000+b))throw Error('unordered or duplicate');roots.add(a*5000000+b);let primitive=cn[j];if(!primitive.every(k=>entails(a,k)||entails(b,k)))throw Error('uncovered physical literal '+a+','+b);checks+=primitive.length;used.add(j);
 let d0=x?ix.get(hashkey(...x)):null,d1=y?ix.get(hashkey(...y)):null;if(!!car.has(a)!==!!d0 || !!car.has(b)!==!!d1)throw Error('missing carrier');if((d0&&!d0.keys.has(a))||(d1&&!d1.keys.has(b)))throw Error('wrong row');donors+=Number(!!d0)+Number(!!d1);if(d0&&d1){both++;if(d0!==d1){if(d0.s===d1.s)throw Error('different rows of same mark');let common=0;for(let d of d0.axis)if(d1.axis.has(d)){++common;if(!d0.zero.has(d)||!d1.zero.has(d))throw Error('common nonshort');}if(common>1)throw Error('two common axes');}}else one++;
 const cacheKey=(d0?'r'+hashkey(d0.s,d0.id):'s'+a)+','+(d1?'r'+hashkey(d1.s,d1.id):'s'+b);if(!oldPairCache.has(cacheKey)){let E=new Set([...(d0?d0.keys:[a]),...(d1?d1.keys:[b])]);if(!previousOK(E))throw Error('predecessor rejected a stored donor '+a+','+b);oldPairCache.set(cacheKey,true);}}
 return {distinct:roots.size,primitive_literals_verified:checks,source_obstructions_used:used.size,distinct_carrier_literal_queries:memo.size,positive_physical_donors:donors,both_carriers:both,one_carrier:one,distinct_prechecked_two_root_cubes:oldPairCache.size};
}

const raw=read('29404cd6ed5e1e34980068ddb9c6af26f12ac82e',root+'/native-59984-physical.json');
check(hash(inflate(raw.grouped_zlib_base64,raw.grouped_bytes))===raw.grouped_sha256,'native bytes');
const dead=read('ccd7b49f4d78f60e9d5cfccf34991914269bb360',root+'/native-59959-horn.json');
const rejected=new Set(dead.rows.map(x=>8192*x.native[0]+x.native[1]));
const groups=nativeLedger(inflate,raw).map(g=>g.filter(r=>!rejected.has(8192*r.s+r.id)));

const new655=read('7d2c089ae7e148fbc1aefd67d90c77962675fc42',"research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/short-domain/direction-33-native/aperiodic-optional/class-expansion/primary1660-support24/fourth/pair19-24/next-required/bare-four-native-worlds-655.json").records.map(r=>r.keys);
const new634=read('db5d2366fda485fecec0c0280600c44f880dea82',"research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/nonvector-plane-1/bare-after-39/ambient-mining/signed-pencil-41/conditional-membership/translated-work/deeper-equations/native/ambient-clauses/all-fragments/three-join-frontier/pair-saturation/native19-427/ambient-all-fragments/one-short-companions.json").pairs;
const clauses=new655.concat(new634);
const old=prior.concat(older2784,extra,read('b00d51b8ea74b2535ec1ed226305073a51ca978a',"research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/short-domain/direction-33-native/aperiodic-optional/class-expansion/primary1660-support24/fourth/pair19-24/next-required/world-107-native29-forced.json").bare_clauses.clauses.map(r=>r.keys),
  read('fcc998ddf7d83fedee1660ff5881dafc5754b5d2',"research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/short-domain/direction-33-native/aperiodic-optional/class-expansion/primary1660-support24/fourth/pair19-24/next-required/bare-rare-world-133.json").records.map(r=>r.keys),[[116660,246581,1725543],[116660,246581,3164589],[116660,246581,754187],[116660,246581,1651185],[116660,246581,1922779],[116660,246581,1739020],[116660,200839,246581],[246581,1725543,3164589],[246581,1651185,1725543],[246581,1725543,1922779],[246581,1725543,1739020],[200839,246581,1725543],[246581,1666504,3164589],[246581,754187,3164589],[246581,1651185,3164589],[246581,1651185,1666504],[246581,1666504,1922779],[246581,1666504,1739020],[200839,246581,1666504],[246581,754187,1651185],[246581,754187,1922779],[246581,754187,1739020],[200839,246581,754187]]);
const previous209=reader(read('6573927babf9ffe44952fb47853dd39b58935283',root+'/carrier-2784/canonical-209851.json').leb128_base64);
let lastA=0,lastB=0;
while(!previous209.ended()){let d=previous209.uint();lastA+=d;lastB=(d?0:lastB)+previous209.uint();pairs.push([lastA,lastB]);}
for(const e of read('5a830116921e9dda33256b3596132467b92d0e84',"research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/carrier-137/signed-pairs-2233.json").records)pairs.push(e.slice(0,2));
const rooted=reader(read('a8a89875d174488edeca65a5d99fa4778a430529',root+'/root-246581/second-family-native-252.json').conditional_keys_delta_LEB128);
let key=0;while(!rooted.ended()){key+=rooted.uint();pairs.push([Math.min(246581,key),Math.max(246581,key)]);}
const mask=read('d4706b33e6d9de69e4727e47778f4975c0e6ce64',root+'/absolute-signed-638235.json');
const bits=inflate(mask.bitmask_zlib_base64,mask.uncompressed_bytes);
const n=2187,neg=new Uint16Array(n);for(let i=1;i<n;i++)neg[i]=3*neg[Math.floor(i/3)]+(3-i%3)%3;
function plus(x,y){let r=0;for(let i=1;i<n;i*=3){r+=i*((x%3+y%3)%3);x=Math.floor(x/3);y=Math.floor(y/3);}return r;}
function rep(x){return Math.min(x,neg[x]);}
const promoted=[107434,107602,109278,210489,564433,565884,565938,751831,1018320,1048874,308145,544292,902636,1719679,1922866,285403,1601494,1990819,32669,117711,660659,751730,203922,564456,565238,565574,566164,566305,727764,752189,1017905,1018528,554740,555224,965240,2130296,2480138,32262,32295,344835,29018,29417,324605,1651909,233020,335762,1752347];
for(let key of promoted){let t=key%n,d=(key-t)/n;for(let a of [d,rep(plus(d,t)),rep(plus(d,neg[t]))]){let k=a*n+t;bits[k>>3]|=1<<(k%8);}}
check(hash(bits)==='09380d3bca1edbc6da229da7e50cc64e85ac5dc0b36656932df348e70a6a855f','verified 638376 predecessor');
const proven=[];function donor(n){return n?[(n-1)%36,Math.floor((n-1)/36)]:null;}
for(let first=0;first<97726;first+=18000){
  const shard=read(proof,root+'/carrier-655-634/pairs-'+String(first).padStart(6,'0')+'.json');
  const r=reader(shard.leb128_base64);check(shard.first===proven.length && hash(r.raw)===shard.raw_sha256,'shard');
  let a=0,b=0;while(!r.ended()){const d=r.uint();a+=d;b=(d?0:b)+r.uint();proven.push([a,b,r.uint(),donor(r.uint()),donor(r.uint())]);}
  check(proven.length===shard.past,'shard size');
}
check(pairDigest(proven)==='4e700b3076cc3745238487010c76f9a3fe70505447b63ea1baebaaf461c04ebb','all pair values');
const verdict=independentConsequences(groups,clauses,proven,bits,old,pairs);
check(verdict.distinct===97726 && verdict.primitive_literals_verified===197282 && verdict.positive_physical_donors===167713,'scope');
console.log(JSON.stringify(verdict));
