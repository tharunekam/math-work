import { pathToFileURL } from 'node:url';
import { readFileSync } from 'node:fs';
import { createHash } from 'node:crypto';
import { inflateSync } from 'node:zlib';
import { join } from 'node:path';
import { allTemplateTables } from '../../../nonvector-plane-1/native-pair-census/pencil-41/verify-through-vector-spaces.mjs';

function verifyNativeGrades({N,F,add,sub,rep,opp,baseSigned,first,second,flags,negativeMask,templateBank,additional,axis,total,proof}){
 const fail=x=>{throw Error(x)},eq=(v,w)=>v===w||fail('mismatched '+v+' and '+w),dir=x=>rep[x],key=a=>a.slice().sort((u,v)=>u-v).join(',');
 const T=Array.from(baseSigned),previous=[first,second].map(h=>new Map(h));
 for(const [a,t] of [...first,...second,[1322,0],[271,850],...additional,[axis,total]])for(const b of [dir(a),dir(add(a,t)),dir(sub(a,t))])for(const x of [b,opp[b]]){if(T[x]>=0)eq(T[x],t);T[x]=t;}
 const shortT=new Set(Array.from({length:N},(_,i)=>i).filter(i=>i>0&&i===dir(i)&&T[i]===0)),loc=[];for(let i=1;i<27;i++)if(dir(i)===i)loc.push(i);
 const templates=[];for(let i=0;i<3744;i++)if(templateBank[i*13]===3)templates.push(i);eq(templates.join(','),proof.bankrows.join(','));eq(templates.length,108);
 const V0=[0,axis,opp[axis]].flatMap(x=>[0,total,opp[total]].map(y=>add(x,y))),seen=new Set(V0);eq(seen.size,9);eq(proof.grades.length,121);
 let physical=0,accepted=[],ruleHits=Array(proof.rules.length).fill(0);
 for(const [w,code] of proof.grades){
  if(seen.has(w))fail('overlapping complement '+w);const H=[...V0,...V0.map(q=>add(q,w)),...V0.map(q=>sub(q,w))];
  // The proof encodes its local coordinates as j=i+3k+9l. V0 above has the two fast digits reversed.
  const pts=Array.from({length:27},(_,i)=>{const q=(b,k)=>k===0?0:(k===1?b:opp[b]);return add(q(axis,i%3),add(q(total,Math.floor(i/3)%3),q(w,Math.floor(i/9))));});
  eq(new Set(H).size,27);eq(key(H),key(pts));for(const x of H)seen.add(x);
  const hv=new Set(H),A=new Set(pts.filter(x=>x&&dir(x)===x));eq(A.size,13);
  const flag=(f,x,n)=>{if(!Number.isInteger(f)||f<0||f>=F||!Number.isInteger(x)||x<0||x>=N)fail('coordinate');eq(flags[f*N+x],n);},contains=(s,x)=>s.has(x)||fail('expected member '+x);
  const planeTriple=(a,t,f,x,y,z)=>{eq(new Set([x,y,z]).size,3);for(const u of [x,y,z])flag(f,u,1);for(const u of [sub(x,y),sub(y,z)])contains(hv,u);contains(new Set([dir(sub(x,y)),dir(sub(y,z)),dir(sub(z,x))]),a);eq(add(add(x,y),z),t);};
  function check(index,cells){
   if(!Number.isInteger(index)||index<0||index>=proof.rules.length)fail('invalid rule');ruleHits[index]++;const [type,...v]=proof.rules[index], [a,t,f,x,y,z]=v;
   if(cells===null){
    if(type==='distinct_hosts'){const [h,u,b,miss]=v;eq(new Set([u,b]).size,2);for(const q of [u,b]){contains(A,q);contains(previous[h],q);}contains(A,miss);eq(previous[h].has(miss),false);}
    else if(type==='known_nonshort_space'){const [arm,value,hit,miss]=v;eq(T[arm],value);if(value<=0)fail('short');const line=new Set([arm,dir(value),dir(add(arm,value)),dir(sub(arm,value))]);eq(line.size,4);contains(line,hit);contains(line,miss);contains(A,hit);eq(A.has(miss),false);}
    else if(type==='four_positive_coset'){const [frag,...xx]=v;eq(new Set(xx).size,4);for(const p of xx){flag(frag,p,1);contains(hv,sub(p,xx[0]));}}
    else if(type==='two_mandatory_coset_triples'){planeTriple(a,...v.slice(1,6));planeTriple(a,...v.slice(6,11));if(v[1]===v[6])fail('consistent sums');}
    else fail('space-level rule '+type);return;
   }
   if(type==='three_short_collinear'){const pts=new Set([...shortT,...[...cells].filter(r=>!r[1]).map(r=>r[0])]);eq(new Set(v).size,3);v.forEach(q=>contains(pts,q));contains(new Set([dir(sub(a,t)),dir(add(a,t))]),f);return;}
   eq(cells.get(a),t);
   if(type==='known_value'){eq(T[a],f);if(f<0||f===t)fail('known value');}
   else if(type==='certified_forbidden_cell'){const id=N*a+t;eq((negativeMask[id>>3]>>(id&7))&1,1);}
   else if(type==='forbidden_third'){flag(f,x,1);flag(f,y,1);flag(f,z,2);eq(dir(sub(x,y)),a);eq(add(add(x,y),z),t);}
   else if(type==='mandatory_coset_value'){const [arm,val,other,...v0]=v;if(val===other)fail('same sums');planeTriple(arm,other,...v0);}
   else fail('table-level rule '+type);
  }
  if(typeof code==='number'){check(code,null);physical+=108;continue;}eq(code.length,108);
  for(let i=0;i<108;i++){const ti=templates[i],cs=new Map(loc.map((q,j)=>[dir(pts[q]),pts[templateBank[ti*13+j]]]));eq(cs.size,13);eq(cs.get(axis),total);physical++;
   if(code[i]===-1)accepted.push([...cs].sort((a,b)=>a[0]-b[0]));else check(code[i],cs);}
 }
 eq(seen.size,N);eq(physical,13068);if(ruleHits.some(x=>!x))fail('unused rule');eq(JSON.stringify(accepted.slice().map(c=>JSON.stringify(c)).sort()),JSON.stringify(proof.good.map(h=>JSON.stringify(h.cells)).sort()));return {tested:physical,spaces:121,accepted:accepted.length,primitiveRules:ruleHits.length};
}
// Independent literal replay of each join in an overfull pencil component.
function verifyTwoHostPencil({add,sub,opp,rep,native,flags,primary,secondary,extra,additionalHosts,witness}) {
  const N=2187,need=(v,why)=>{if(!v)throw Error(why);};
  const T=Int16Array.from(native),H=[];
  for(const h of [primary,secondary,...additionalHosts]){
    const points=new Set([0]);for(const[d,t]of h){need(T[d]<0||T[d]===t,'signed vector compatibility');T[d]=T[opp[d]]=t;points.add(d);points.add(opp[d]);}need(points.size===27,'27-point vector plane');H.push(points);
  }
  for(const[d,t]of extra){need(T[d]<0||T[d]===t,'known scalar compatibility');T[d]=T[opp[d]]=t;}
  const [d,t]=witness.pencil,L=witness.line;
  need(T[d]===t && L.length===3 && L[0]===0 && L[1]===d && L[2]===sub(t,d) && new Set(L).size===3,'actual common line');
  const owner=new Map(); const group=x=>owner.get(x)||new Set([x]);
  for(const row of witness.events){
    const [x,y,rule,...data]=row;need(!L.includes(x)&&!L.includes(y)&&x!==y,'distinct off-line endpoints');
    if(rule===0){
      const [l]=data;need(L.includes(l)&&T[rep[sub(l,x)]]===add(l,add(x,y)),'third on line through a pencil point');
    }else if(rule===1){
      const [f,s,l,m]=data;need(l!==m&&L.includes(l)&&L.includes(m),'shared two points of common line');
      for(const z of [x,y,l,m])need(flags[f*N+sub(z,s)]===1,'translated compulsory fragment incidence');
    }else if(rule===2){
      const h=H[data[0]];need(h && [...L,x,y].every(z=>h.has(z)),'pair and entire pencil line lie in the required vector plane');
    }else if(rule===3){
      const [z]=data;need(x!==z&&!L.includes(z)&&group(x).has(z),'old off-line component justified');
      need(T[rep[sub(x,z)]]===add(x,add(y,z)),'third of a determined internal join');
    }else throw Error('unknown rule');
    const a=group(x),b=group(y);need(!a.has(y),'nonredundant witness');
    for(const u of b)a.add(u);for(const u of a)owner.set(u,a);
  }
  const proved=[...group(witness.points[0])].sort((a,b)=>a-b);
  need(JSON.stringify(proved)===JSON.stringify(witness.points)&&proved.length>=25,'component exceeds capacity 27 minus 3');
  return witness.events.length;
}

function verifyAdditionalNativeHosts({cert, flags, first, secondary, native, templateBank, negativeMask, geometry}) {
  const eq=(a,b)=>{if(JSON.stringify(a)!==JSON.stringify(b))throw Error('certificate mismatch');};
  const {N,F,add,sub,opp,rep}=geometry;
  eq(cert.sample,323);eq(cert.conditional_on,[1297,1834]);
  if(!first.some(([d,t])=>d===1297&&t===1834))throw Error('incorrect first host');
  const fixed=[[1322,0],[271,850],[1121,850],[1308,850],...cert.extra], local=Array.from({length:26},(_,i)=>i+1).filter(x=>rep[x]===x);
  for(let j=0;j<templateBank.length;j++){const t=templateBank[j];if(t&&!templateBank[13*Math.floor(j/13)+local.indexOf(rep[t])])throw Error('short fourth axis');}
  if(!cert.constraints.length)throw Error('no exhaustive native partitions');
  let choices=0, joins=0;const pending=[];
  for(const c of cert.constraints){
    const {axis,total,proof,cases}=c;if(!total||native[axis]!==total)throw Error('missing native orbit');
    const receipt=verifyNativeGrades({...geometry,baseSigned:native,first,second:secondary,flags,negativeMask,templateBank,additional:cert.extra,axis,total,proof});eq(receipt,c.literal);choices+=receipt.tested;
    const keys=a=>a.map(q=>JSON.stringify(q.cells)).sort();eq(keys(cases),keys(proof.good));const open=[];
    for(const h of cases){if(!h.witness){eq(h.joins,0);open.push(h.cells);continue;}eq(h.witness.reason,'capacity');
      const n=verifyTwoHostPencil({...geometry,native,flags,primary:first,secondary:secondary,additionalHosts:[h.cells],extra:fixed,witness:h.witness});eq(n,h.joins);joins+=n;}
    pending.push(open);
  }
  const expected=pending.reduce((a,list)=>a.flatMap(prefix=>list.map((h,i)=>[...prefix,i])),[[]]);
  eq(cert.joint_trials.map(t=>t.choice),expected);
  for(const trial of cert.joint_trials){const hosts=trial.choice.map((i,j)=>pending[j][i]),w=trial.witness;
    if(w.reason==='capacity'){const n=verifyTwoHostPencil({...geometry,native,flags,primary:first,secondary:secondary,additionalHosts:hosts,extra:fixed,witness:w});eq(n,trial.joins);joins+=n;}
    else if(w.reason==='three_collinear_shorts'){const [a,b,c]=w.short,S=new Set(fixed.filter(r=>r[1]===0).map(r=>r[0]));for(let i=1;i<N;i++)if(rep[i]===i&&native[i]===0)S.add(i);for(const h of [first,secondary,...hosts])for(const [d,v]of h)if(v===0)S.add(d);
      if(new Set(w.short).size!==3||![a,b,c].every(x=>S.has(x))||![rep[add(a,b)],rep[sub(a,b)]].includes(c))throw Error('unproved cap conflict');}
    else if(['different_signed_values','shared_two_directions','common_nonshort'].includes(w.reason)){
      const H=[first,secondary,...hosts].map(h=>new Map(h)),a=H[w.i],b=H[w.j];if(!a||!b||w.i===w.j)throw Error('bad host pair');
      if(w.reason==='different_signed_values'){if(!a.has(w.x)||!b.has(w.x)||a.get(w.x)===b.get(w.x))throw Error('matching signed cell');}
      else{const common=[...a.keys()].filter(x=>b.has(x));if(common.length===13)throw Error('hosts can coincide');if(w.reason==='shared_two_directions'&&common.length<2)throw Error('small intersection');if(w.reason==='common_nonshort'&&(!common.includes(w.x)||a.get(w.x)===0&&b.get(w.x)===0))throw Error('unproved nonshort intersection');}}
    else throw Error('unknown joint witness');
  }
  return {table_choices:choices,geometric_join_steps:joins,joint_combinations:expected.length,remaining:0};
}

function verifyRow(args) {
  const {cert,sourceCatalogue}=args,row=sourceCatalogue[cert.row];
  for(const field of ["prior","basis","template","t850","table"]) {
    if(JSON.stringify(row[field])!==JSON.stringify(cert.case[field]))throw Error('signed secondary row differs from complete catalogue');
  }
  if(cert.secondary_sum!==cert.case.t850)throw Error('secondary signed sum');
  return {row:cert.row,D850:cert.secondary_sum,...verifyAdditionalNativeHosts({...args,secondary:cert.case.table})};
}

export {verifyNativeGrades, verifyTwoHostPencil, verifyAdditionalNativeHosts, verifyRow};
if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
const [data,flagPath,recordPath]=process.argv.slice(2);
const boundPath=process.argv[5];
if(!data||!flagPath||!recordPath||!boundPath)throw Error('Usage: node verify-row.mjs SHORT_DOMAIN FLAGS CASE_JSON PRIOR_CHECKPOINT_JSON');
const read=name=>JSON.parse(readFileSync(join(data,name))),hash=b=>createHash('sha256').update(b).digest('hex');
const unzip=(s)=>inflateSync(Buffer.from(s,'base64')),N=2187,F=3481,cert=JSON.parse(readFileSync(recordPath));
const flags=readFileSync(flagPath);
if(flags.length!==F*N||hash(flags)!==cert.physical_sha256)throw Error('physical ledger checksum');
const aa=new Uint16Array(N*N),opp=new Uint16Array(N),rep=new Uint16Array(N);
for(let x=0;x<N;x++)for(let y=0;y<N;y++)aa[x*N+y]=(x+y)%3+3*aa[(x/3|0)*N+(y/3|0)];
const add=(x,y)=>aa[x*N+y];for(let x=0;x<N;x++){opp[x]=add(x,x);rep[x]=Math.min(x,opp[x]);}
const sub=(x,y)=>add(x,opp[y]),native=new Int16Array(N).fill(-1);native[1]=native[2]=0;
const s=read('direct-census.json').sample_record;
for(const [a,b,c] of s.specification){const pts=[a,b,c].map((r,i)=>3*s.rows[r].reduce((u,v)=>3*u+v,0)+(s.phases[r]+(i===2))%3);
 const sum=add(pts[0],add(pts[1],pts[2]));for(const x of pts)for(const y of pts)if(x!==y)native[sub(x,y)]=sum;}
const meta=JSON.parse(readFileSync(boundPath));
let records=meta.records||(meta.verified?[meta]:[]);
if(meta.records_zlib_base64){const archived=unzip(meta.records_zlib_base64);if(hash(archived)!==meta.records_sha256)throw Error('archived checkpoint');records=JSON.parse(archived);}
const prior=records.find(q=>q.row===cert.row);
if(!prior||!prior.verified||prior.status!=='bounded'||prior.physical_sha256!==cert.physical_sha256||JSON.stringify(prior.required_lines)!==JSON.stringify(cert.extra))throw Error('wrong physical checkpoint or signed consequences');
const k=cert.case.prior,first=read('vector-1297-rare-models.json').find(r=>r.t===1834&&r.template===k).table;
const old=read('signed1834-'+k+'-full-45-mask.json'),horn=read('signed1834-saturated-affine-horn.json').models.find(m=>m.template===k).mask;
const negativeMask=unzip(old.bitmask_zlib_base64),h=unzip(horn.z);
if(hash(negativeMask)!==old.bitmask_sha256||hash(h)!==horn.sha)throw Error('conditional inputs');
for(let i=0;i<negativeMask.length;i++)negativeMask[i]|=h[i];if(hash(negativeMask)!==cert.negative_mask_sha256)throw Error('conditional signed mask');
const templateBank=Uint8Array.from(allTemplateTables().balanced.flat());
if(hash(templateBank)!=='e3b6ca70448aef7be26237a011914ba08834230fbc91d1d00d3765dc2b24cee4')throw Error('canonical signed table catalogue');
const q=read('signed850-complete-double-pencil.json'),bytes=unzip(q.rows_zlib_base64);
if(hash(bytes)!==q.rows_sha256)throw Error('secondary catalogue');
console.log(JSON.stringify(verifyRow({cert,flags,first,native,templateBank,negativeMask,geometry:{N,F,add,sub,opp,rep},sourceCatalogue:JSON.parse(bytes)})));
}
