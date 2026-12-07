import {execFileSync} from 'node:child_process';
import {inflateSync} from 'node:zlib';
import {writeFileSync} from 'node:fs';

// Run from a checkout containing all pinned predecessors:
// node replay-root-246581.mjs native-domains.json
const paths=[
  [
    "e",
    "research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/nonvector-plane-1/bare-after-39/ambient-mining/signed-gluing/complete-census-636579.json",
    "550ff54654db96f02b74516b899959bb5af7ab8b"
  ],
  [
    "o",
    "research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/canonical-73237.json",
    "4cd385ab4247ccf84e1a5aa31b4d7907821d7d59"
  ],
  [
    "c",
    "research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/short-domain/direction-33-native/aperiodic-optional/class-expansion/primary1660-support24/fourth/pair19-24/next-required/canonical-2784-clauses.json",
    "c68cd83aa004e209e97a8b937f87691e2a159d8e"
  ],
  [
    "b1",
    "research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/carrier-9735/canonical-320158.json",
    "2c8f2dee745a27fab480b96e4d31feda08aebe50"
  ],
  [
    "b2",
    "research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/carrier-2784/canonical-209851.json",
    "6573927babf9ffe44952fb47853dd39b58935283"
  ],
  [
    "abs",
    "research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/absolute-signed-638235.json",
    "d4706b33e6d9de69e4727e47778f4975c0e6ce64"
  ],
  [
    "pack",
    "research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/native-59984-physical.json",
    "29404cd6ed5e1e34980068ddb9c6af26f12ac82e"
  ],
  [
    "dead",
    "research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/native-59959-horn.json",
    "ccd7b49f4d78f60e9d5cfccf34991914269bb360"
  ],
  [
    "m0",
    "research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/native-59982-arc-partners.json",
    "b701dc442f13511bb15d60f8a4e920a618f87854"
  ],
  [
    "m1",
    "research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/native-59982-arc-plus268.json",
    "be5c1a43d36404a53d141eabdb1081dc165abaad"
  ],
  [
    "m2",
    "research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/native-59982-arc-73237.json",
    "13355c5da3640d2e9d6b97e4afea7e4a983b4536"
  ],
  [
    "directData",
    "research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/nonvector-plane-1/bare-after-39/ambient-mining/signed-pencil-41/conditional-membership/translated-work/deeper-equations/native/ambient-clauses/all-fragments/three-join-frontier/pair-saturation/native19-427/five-plane-binary-witnesses.json",
    "f897132e18c45e62183e93fcb8ee4e333bebd8d3"
  ],
  [
    "allDirect",
    "research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/nonvector-plane-1/bare-after-39/ambient-mining/signed-pencil-41/conditional-membership/translated-work/deeper-equations/native/ambient-clauses/all-fragments/three-join-frontier/pair-saturation/native19-427/ambient-1635-conditional-families.json",
    "f6852b893cd3aa04a71bfe5deb52f315a653912e"
  ],
  [
    "carrier26",
    "research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/carrier-2784/root-246581-additional-26.json",
    "1bb6365b0747f026b66658b0c9925dd5d4a6664e"
  ],
  [
    "triangle",
    "research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/nonvector-plane-1/bare-after-39/ambient-mining/signed-pencil-41/conditional-membership/translated-work/deeper-equations/native/ambient-clauses/all-fragments/three-join-frontier/pair-saturation/native19-427/separated-plane-26-certificates.json",
    "a06cd4f2dc5dca325d893bd4add3e878ebdc6026"
  ]
];
const data={};
for(const [field,path,ref] of paths){
 const x=JSON.parse(execFileSync('git',['show',ref+':'+path],{maxBuffer:16000000}));
 data[field]=field==='e'?x.edges:x;
}
if(!Uint8Array.fromBase64)Uint8Array.fromBase64=s=>Uint8Array.from(Buffer.from(s,'base64'));
function inflate(s,n){const v=Uint8Array.from(inflateSync(Buffer.from(s,'base64')));if(v.length!==n)throw Error('inflation size');return v;}

function nativeLedger(inf,j){const b=inf(j.grouped_zlib_base64,j.grouped_bytes),d=new DataView(b.buffer);let p=0;const u=()=>b[p++],h=()=>{let v=d.getUint16(p,true);p+=2;return v;},w=()=>{let v=d.getUint32(p,true);p+=4;return v;};let neg=new Uint16Array(2187);for(let i=1;i<2187;i++)neg[i]=(3-i%3)%3+3*neg[i/3|0];let groups=[];for(let s=0;s<36;s++){if(u()!==s)throw Error('support');let ng=h(),rows=[];for(let k=0;k<ng;k++){let axes=Array.from({length:13},h),nr=h();for(let i=0;i<nr;i++){let id=h(),v=[0,...Array.from({length:3},()=>{let x=u();return (x&16?neg[axes[x&15]]:axes[x&15]);})],mask=w();let signs=axes.map((a,i)=>[a,v[(mask>>>(2*i))&3]]);let cells=[];for(let t of v.slice(1)){let a=Math.min(...signs.filter(q=>q[1]===t).map(q=>q[0]));cells.push(a*2187+t);}for(let [a,t] of signs)if(!t)cells.push(2187*a);if(cells.length!==7)throw Error('row width');rows.push({s,id,signs,cells});}}rows.sort((a,b)=>a.id-b.id);if(rows.length!==j.support_counts[s])throw Error('wrong population');groups.push(rows);}if(p!==b.length)throw Error('input suffix');return groups;}

function nativeArc(data,inflate,decode,first,past,additionalDead=[]){
function leb(s){const raw=Uint8Array.fromBase64(s);let p=0;return {next(){let x=0,m=1;for(;;){if(p>=raw.length||m>2**35)throw Error('LEB128');const k=raw[p++];x+=(k&127)*m;if(k<128)return x;m*=128;}},end(){return p===raw.length;}};}
function clauses(j,dictMode){let r=leb(j.packed_base64),dict=[];if(dictMode){let n=r.next(),x=0;while(n--)dict.push(x+=r.next());}let prev=[],all=[];while(!r.end()){let pre=r.next(),count=r.next(),z=prev.slice(0,pre),last=z.at(-1)||0;while(count--)z.push(last+=r.next());all.push(dictMode?z.map(k=>dict[k]):z);prev=z;}return all;}
const newC=clauses(data.c,false).concat([[245712,668149,1629373,1797714,3164589],[668149,1979235,3164589],[246581,1651185,3164589]]);newC.push(...data.newB,...data.newT); const prior=clauses(data.o,true).concat(newC);
let binaries=new Set,r1=leb(data.b1.packed_base64),r2=leb(data.b2.leb128_base64),key=(a,b)=>Math.min(a,b)*5000000+Math.max(a,b);let a=0,b=0;
while(!r1.end()){a+=r1.next();let b=0,n=r1.next();while(n--)binaries.add(key(a,b+=r1.next()));}a=0;while(!r2.end()){let d=r2.next();a+=d;b=(d?0:b)+r2.next();binaries.add(key(a,b));}if(binaries.size!==530009)throw Error('joint binary count');
let posted=new Map,freq=new Map;for(let c of prior)for(let k of c)freq.set(k,(freq.get(k)||0)+1);for(let c of prior){let a=c.reduce((a,b)=>freq.get(a)<=freq.get(b)?a:b);if(!posted.has(a))posted.set(a,[]);posted.get(a).push(c);}
const G=decode(inflate,data.pack).map(g=>g.filter(r=>r.s!==19||![2815,4225].includes(r.id))),index=new Map,by=[],rows=G.flat(),n=rows.length,dead=new Set(data.dead.rows.map(x=>8192*x.native[0]+x.native[1]).concat(additionalDead));rows.forEach((r,i)=>{r.i=i;index.set(r.s*8192+r.id,i);});const mat=new DataView(inflate(data.m0.columns_zlib_base64,72*n).buffer);
for(const blob of [inflate(data.m1.changes_zlib_base64,data.m1.changed_entries*8),Uint8Array.fromBase64(data.m2.change_records_base64)]){const v=new DataView(blob.buffer);for(let p=0;p<blob.length;p+=8){let old=v.getUint16(p+4,true),idx=index.get(8192*v.getUint8(p)+v.getUint16(p+1,true)),offset=2*(v.getUint8(p+3)*n+idx);if(mat.getUint16(offset,true)!==old)throw Error('old matrix');mat.setUint16(offset,v.getUint16(p+6,true),true);}}
const N=2187,neg=new Uint16Array(N);for(let j=1;j<N;j++)neg[j]=3*neg[j/3|0]+(3-j%3)%3;function add(x,y){let s=0,h=1;while(x||y){s+=h*((x%3+y%3)%3);h*=3;x=x/3|0;y=y/3|0;}return s;}function rep(x){return Math.min(x,neg[x]);}
let fixed=new Set([N]),car=new Map,owner=new Map,ent=new Map,horn=new Map(data.e),cached=new Map,axisMeta=new Map;
for(let g of G){const common=g[0].cells.filter(k=>g.every(r=>r.cells.includes(k)));if(common.length!==1)throw Error('mark');fixed.add(common[0]);by.push(new Map(g.map(r=>[r.id,r])));}
for(let r of rows){r.dead=dead.has(8192*r.s+r.id);if(r.dead)continue;r.free=r.cells.filter(k=>!fixed.has(k));r.zero=r.signs.filter(d=>d[1]===0).map(d=>d[0]);r.axes=r.signs.map(d=>d[0]);for(let k of r.free)if(k%N){if(!car.has(k)){car.set(k,[]);ent.set(k,new Set(r.free));}car.get(k).push(r);let s=ent.get(k);for(let x of s)if(!r.free.includes(x))s.delete(x);owner.set(k,r.s);}}
function reach(k){if(!cached.has(k)){let s=new Set([k]);for(let q of s){for(let x of (horn.get(q)||[]))s.add(x);for(let x of (ent.get(q)||[]))s.add(x);}cached.set(k,s);}return cached.get(k);}
function meta(k){if(!axisMeta.has(k)){let t=k%N,d=(k-t)/N;axisMeta.set(k,{k,t,arms:t?[d,rep(add(d,t)),rep(add(d,neg[t]))]:[d],hole:rep(t)});}return axisMeta.get(k);}
const bare=new Map,holes=new Map,bits=inflate(data.abs.bitmask_zlib_base64,data.abs.uncompressed_bytes);for(let a of fixed){let m=meta(a);for(let d of m.arms)bare.set(d,m.t);if(m.t)holes.set(m.hole,a);}
for(let r of rows){if(r.dead)continue;r.ext=new Set(r.free);for(let q of r.free)for(let x of reach(q))r.ext.add(x);r.expanded=r.ext.size>r.free.length;r.secants=new Set;let a=[1,...r.zero];for(let i=1;i<a.length;i++)for(let j=0;j<i;j++){r.secants.add(rep(add(a[i],a[j])));r.secants.add(rep(add(a[i],neg[a[j]])));}}
const newByKey=new Map;for(let c of newC)for(let x of c){if(!newByKey.has(x))newByKey.set(x,[]);newByKey.get(x).push(c);}
function crossings(r){let cls=new Set;for(let k of r.ext)for(let c of newByKey.get(k)||[])cls.add(c);let one=new Set,more=[];for(let c of cls){const z=c.filter(k=>!r.ext.has(k));if(!z.length)throw Error('unfiltered single native row');if(z.length===1)one.add(z[0]);else more.push(z);}return {one,more};}
let expandedChecks=0;
function objection(r,p,previous,h) {
 if(p.dead)return 'retired';
 if(!previous){let common=r.axes.filter(x=>p.axes.includes(x));if(common.length>1||common.some(x=>!r.zero.includes(x)||!p.zero.includes(x)))return 'native-intersection';if(r.zero.some(x=>p.secants.has(x))||p.zero.some(x=>r.secants.has(x)))return 'native-cap';}
 for(let a of p.ext)if(h.one.has(a))return 'new-conjunction';if(h.more.some(c=>c.every(k=>p.ext.has(k))))return 'new-conjunction';
 if(previous&&!r.expanded&&!p.expanded)return null;
 expandedChecks++;
 let S=new Set([...r.ext,...p.ext]); for(let cond of data.implications)if(cond.hypotheses.every(x=>S.has(x)))for(let k of reach(cond.forced_family))S.add(k); let assign=new Map,hs=new Map,short=new Set([1]),needed=new Map;
 for(let k of S){const m=meta(k);if((bits[k>>>3]>>(k&7))&1)return 'forbidden-cell';
  if(m.t){if((holes.has(m.hole)&&holes.get(m.hole)!==k)||(hs.has(m.hole)&&hs.get(m.hole)!==k))return 'repeated-hole';hs.set(m.hole,k);}else short.add(m.arms[0]);
  for(let d of m.arms){if((bare.has(d)&&bare.get(d)!==m.t)||(assign.has(d)&&assign.get(d)!==m.t))return 'unequal-sign';assign.set(d,m.t);}
  if(owner.has(k)){let s=owner.get(k);if((s===r.s&&!r.cells.includes(k))||(s===p.s&&!p.cells.includes(k)))return 'fixed-host';if(s!==r.s&&s!==p.s){if(!needed.has(s))needed.set(s,[]);needed.get(s).push(k);}}
 }
 for(let s of short)if(holes.has(s)||hs.has(s))return 'short-hole';const zz=[...short];for(let i=1;i<zz.length;i++)for(let j=0;j<i;j++)if(short.has(rep(add(zz[i],zz[j])))||short.has(rep(add(zz[i],neg[zz[j]]))))return 'cap';
 for(let z of needed.values())if(z.length>1&&!car.get(z[0]).some(row=>z.every(k=>row.cells.includes(k))))return 'empty-native-carrier';
 for(let k of S)for(let c of posted.get(k)||[])if(c.every(x=>S.has(x)))return 'clause';
 for(let x of S)for(let y of S)if(x<y&&binaries.has(key(x,y)))return 'projected-binary';
 return null;
}

let out=[]; for(let id of [427,428]){
 const root=by[19].get(id),h=crossings(root),roots=new Set(root.ext);
 let survivors=G.map(g=>g.filter(row=>!row.dead&&(row.s===19?row.id===id:objection(root,row,false,h)===null)));
 if(survivors.some(g=>!g.length)){out.push({id,empty:survivors.map((g,i)=>g.length?-1:i).filter(s=>s>=0)});continue;}
 let all=[...new Set(survivors.flat().flatMap(r=>r.free))].sort((a,b)=>a-b);
 let forced=new Set(roots);for(let g of survivors){for(let k of g[0].ext)if(g.every(z=>z.ext.has(k)))forced.add(k);}
 out.push({id,start:root.cells,active:survivors.map(g=>g.map(r=>r.id)),possible:all,additional_forced:[...forced].filter(k=>!roots.has(k)),previous_entailed:[...roots].sort((a,b)=>a-b)});
}return out;
}

data.newB=[...new Set(data.directData.excluded?.map?.(r=>r.signed_family)||[])].map(x=>[246581,x]);
const records=Buffer.from(data.allDirect.records_base64,'base64');
for(let i=0;i<records.length;i+=32)data.newB.push([246581,records.readUInt32LE(i)]);
for(const x of data.carrier26.evidence)data.newB.push([246581,x.other_signed_family]);
data.newT=data.triangle.results.filter(r=>r.status!=='forces signed line').map(r=>r.hypotheses);
data.implications=data.triangle.results.filter(r=>r.status==='forces signed line');
const result = nativeArc(data, inflate, nativeLedger, 0,36);
if(!process.argv[2])throw Error('supply output filename');
writeFileSync(process.argv[2],JSON.stringify(result)+'\n');
for(const world of result)console.log(world.id,world.active.map(g=>g.length).reduce((a,b)=>a+b,0));
