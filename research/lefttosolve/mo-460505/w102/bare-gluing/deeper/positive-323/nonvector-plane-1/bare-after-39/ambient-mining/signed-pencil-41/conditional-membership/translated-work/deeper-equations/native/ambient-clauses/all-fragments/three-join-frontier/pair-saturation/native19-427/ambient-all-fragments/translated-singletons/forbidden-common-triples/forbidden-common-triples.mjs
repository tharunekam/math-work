import fs from 'node:fs';
import path from 'node:path';
import {fileURLToPath} from 'node:url';
import {inflateSync} from 'node:zlib';
import {N,add,sub,rep,neg,original,sha256} from '../../positive-bare-search.mjs';
const fam=(d,s)=>Math.min(rep(d),rep(add(d,s)),rep(sub(d,s)))*N+s;
const read=f=>JSON.parse(fs.readFileSync(f,'utf8'));
const root=path.resolve(path.dirname(fileURLToPath(import.meta.url)),'../..');
let corpus=root;while(path.basename(corpus)!=='positive-323'){let old=corpus;corpus=path.dirname(corpus);if(old===corpus)throw Error('missing specimen archive')}
const blocked=(mask,d,s)=>!!(mask[(d*N+s)>>3]&(1<<((d*N+s)&7)));
function translationContacts(raw,signs,mask,mark,firstCandidate,endCandidate,premise){
 const points=[],hint=new Int32Array(N*N).fill(-1);let total=0;
 for(let f=0;f<raw.length/N;f++){const p=[];for(let x=0;x<N;x++)if(raw[f*N+x]===1)p.push(x);points.push(p);total+=p.length*(p.length-1)*(p.length-2)/2}
 const link=new Int32Array(total),fragment=new Uint16Array(total),anchor=new Uint16Array(total);let at=0;
 const key=(x,y,z)=>{const a=sub(y,x),b=sub(z,x);return Math.min(a,b)*N+Math.max(a,b)};
 for(let f=0;f<points.length;f++){let p=points[f];for(let i=0;i<p.length;i++)for(let j=0;j<p.length;j++)if(i!==j)for(let k=j+1;k<p.length;k++)if(k!==i){
  const id=key(p[i],p[j],p[k]);anchor[at]=p[i];fragment[at]=f;link[at]=hint[id];hint[id]=at++;}}
 if(at!==total)throw Error('triangle index cardinality');const originalPoints=points[mark],originalAxis=new Int16Array(N).fill(-1);
 for(let [d,s] of signs)originalAxis[d]=s;
 const forbidden=(a,s)=>((mask[(N*a+s)>>3]>>((N*a+s)&7))&1)||(originalAxis[a]>=0&&originalAxis[a]!==s);
 const names=new Set;for(let i=0;i<originalPoints.length;i++)for(let j=0;j<i;j++){let d=rep(sub(originalPoints[i],originalPoints[j]));if(originalAxis[d]>=0)continue;for(let s=0;s<N;s++){let a=rep(add(d,s)),b=rep(sub(d,s));if(s!==d&&s!==neg[d]&&!forbidden(d,s)&&!forbidden(a,s)&&!forbidden(b,s))names.add(Math.min(d,a,b)*N+s)}}
 const eligible=[...names].sort((a,b)=>a-b),newHeads=new Uint8Array(N),witnesses=[];let tested=0,enlarged=0,totalQueries=0,forcedEqual=0;
 for(let ix=firstCandidate;ix<Math.min(endCandidate,eligible.length);ix++){const h=eligible[ix],d=Math.floor(h/N),s=h%N,a=rep(add(d,s)),b=rep(sub(d,s));tested++;newHeads.fill(0);const inside=originalPoints.slice();for(let x of inside)newHeads[x]=1;const steps=[];
 const get=axis=>axis===d||axis===a||axis===b?s:originalAxis[axis];
 for(let i=0;i<inside.length;i++)for(let j=0;j<i;j++){let x=inside[i],y=inside[j],axis=rep(sub(x,y)),t=get(axis);if(t<0)continue;let z=sub(t,add(x,y));if(newHeads[z])continue;if(raw[mark*N+z]===2||inside.length>=27)throw Error('unpruned base case');newHeads[z]=2;inside.push(z);steps.push([x,y,z]);}
 if(!steps.length)continue;enlarged++;let candidate=null;const visited=new Set;
 for(let i=originalPoints.length;i<inside.length&&!candidate;i++)for(let j=0;j<inside.length&&!candidate;j++)if(i!==j)for(let k=j+1;k<inside.length&&!candidate;k++)if(k!==i){
  const x=inside[i],id=key(x,inside[j],inside[k]);for(let z=hint[id];z!==-1&&!candidate;z=link[z]){
   const g=fragment[z],t=sub(x,anchor[z]);if(g===mark&&!t)continue;const code=g*N+t;if(visited.has(code))continue;visited.add(code);totalQueries++;
   const common=inside.filter(y=>raw[g*N+sub(y,t)]===1);
   let reason='four',axis=-1;if(common.length===3){reason='noncollinear';const [l,m,n]=common,tr=add(l,add(m,n));axis=[rep(sub(l,m)),rep(sub(l,n)),rep(sub(m,n))].find(v=>(get(v)>=0&&get(v)!==tr)||blocked(premise,v,tr));if(axis===undefined)continue;if(get(axis)<0)reason="forbidden-sum"}else if(common.length<3)throw Error('invalid indexed common triangle');forcedEqual++;
   let x0=inside.find(y=>raw[g*N+sub(y,t)]===2);let clash=x0===undefined?null:['first-inside-second-exterior',x0,sub(x0,t)];
   if(!clash){let y0=points[g].find(y=>raw[mark*N+add(y,t)]===2);if(y0!==undefined)clash=['first-exterior-second-inside',add(y0,t),y0]}
   const combined=[...new Set([...inside,...points[g].map(y=>add(y,t))])];
   const joined=new Set(combined),combined_steps=[];let consequence=null;
   if(!clash&&combined.length<=27){for(let i=0;i<combined.length&&!consequence;i++)for(let j=0;j<i&&!consequence;j++){const p=combined[i],q=combined[j],axis=rep(sub(p,q)),value=get(axis);if(value<0)continue;const r=sub(value,add(p,q));if(joined.has(r))continue;joined.add(r);combined.push(r);combined_steps.push([p,q,r]);
      if(raw[mark*N+r]===2)consequence=['first-original-exterior',r];else if(raw[g*N+sub(r,t)]===2)consequence=['second-original-exterior',r,sub(r,t)];else if(combined.length>27)consequence=['overfull'];
    }if(!consequence)continue;}
   let triple=common.slice(0,reason==='four'?4:3);
   candidate={family:h,first:mark,second:g,shift:t,original_first_points:originalPoints,extra_positive_joins:steps,common_first_points:triple,equality_reason:reason,mismatch_axis:axis,clash,combined_steps,consequence};
   if(!clash&&combined.length>=28)candidate.twenty_eight_union=combined.slice(0,28);
  }
 }
 if(candidate)witnesses.push(candidate);
 }
 return {mark,indexed_anchored_triangles:at,eligible:eligible.length,first_candidate:firstCandidate,end_exclusive:Math.min(endCandidate,eligible.length),tested,enlarged,queried_translates:totalQueries,forced_equality_contacts:forcedEqual,witnesses}
}
function twoChangingPlanes(raw,base,mask,mark,avoid,handledPartners=[],premise){
 const points=[],owners=Array.from({length:N},()=>[]),native=new Int16Array(N).fill(-1);
 for(let [d,s] of base)native[d]=s;
 for(let f=0;f<raw.length/N;f++){
  let ps=[];for(let x=0;x<N;x++)if(raw[f*N+x]===1)ps.push(x);points.push(ps);let axes=new Set;for(let i=0;i<ps.length;i++)for(let j=0;j<i;j++){let d=rep(sub(ps[i],ps[j]));if(native[d]<0)axes.add(d)}for(let d of axes)owners[d].push(f);
 }
 let global=new Set(avoid),eligible=new Set;const bad=(d,s)=>!!((mask[(d*N+s)>>3]>>((d*N+s)&7))&1)||native[d]>=0&&native[d]!==s;
 for(let i=0;i<points[mark].length;i++)for(let j=0;j<i;j++){let d=rep(sub(points[mark][i],points[mark][j]));if(native[d]>=0)continue;for(let s=0;s<N;s++){let a=rep(add(d,s)),b=rep(sub(d,s)),h=Math.min(a,b,d)*N+s;if(s!==d&&s!==neg[d]&&!global.has(h)&&!bad(d,s)&&!bad(a,s)&&!bad(b,s))eligible.add(h)}}
 let witnesses=[],pairsChecked=0,aligned=0,previouslyForced=0,generatedTwice=0,tried=0;
 const freq=new Uint16Array(N);
 for(let key of [...eligible].sort((a,b)=>a-b)){
  const d=Math.floor(key/N),s=key%N,a=rep(add(d,s)),b=rep(sub(d,s));
  const assigned=axis=>axis===d||axis===a||axis===b?s:native[axis];
  function hull(initial,exteriorTest,allowEarly){
   const ps=initial.slice(),inside=new Set(ps),steps=[];let bad=null;
   if(ps.length>=28)bad=['overfull'];
   if(!bad)for(let i=0;i<ps.length&&!bad;i++)for(let j=0;j<i&&!bad;j++){
    const x=ps[i],y=ps[j],axis=rep(sub(x,y)),sum=assigned(axis);if(sum<0)continue;const z=sub(sum,add(x,y));if(inside.has(z))continue;inside.add(z);ps.push(z);steps.push([x,y,z]);const reason=exteriorTest(z);if(reason)bad=reason;else if(ps.length>=28)bad=['overfull'];
   }
   if(bad&&!allowEarly)throw Error('globally precluded singleton found');return {ps,inside,steps,bad};
  }
  const A=hull(points[mark],z=>raw[mark*N+z]===2?['first-original-exterior',z]:null,false);if(!A.steps.length)continue;tried++;let found=null;
  const partners=new Set([...owners[d],...owners[a],...owners[b]]);
  for(const g of partners){if(found)break;if(handledPartners.includes(g))continue;const B=hull(points[g],z=>raw[g*N+z]===2?['second-original-exterior',z]:null,false);if(!B.steps.length)continue;pairsChecked++;const shifts=[];
   for(let x of A.ps)for(let y of B.ps){const t=sub(x,y);if(++freq[t]===3)shifts.push(t)}
   for(let x of A.ps)for(let y of B.ps)freq[sub(x,y)]=0;
   for(let t of shifts){if(found||g===mark&&!t)continue;const common=A.ps.filter(x=>B.inside.has(sub(x,t)));if(!common.some(x=>raw[mark*N+x]!==1)||!common.some(x=>raw[g*N+sub(x,t)]!==1))continue;
    const nonlinear=common=>{if(common.length>=4)return -2;if(common.length<3)return -1;let [x,y,z]=common,sum=add(x,add(y,z));return [rep(sub(x,y)),rep(sub(x,z)),rep(sub(y,z))].find(k=>(assigned(k)>=0&&assigned(k)!==sum)||blocked(premise,k,sum))??-1;};
    let test=nonlinear(common);if(test===-1)continue;generatedTwice++;let old=common.filter(x=>raw[g*N+sub(x,t)]===1);if(nonlinear(old)!==-1&&old.some(x=>raw[mark*N+x]!==1)){previouslyForced++;continue}aligned++;
    let clash=null;for(let x of A.ps){let y=sub(x,t);if(raw[g*N+y]===2){clash=['first-inside-second-exterior',x,y];break}}if(!clash)for(let y of B.ps){let x=add(y,t);if(raw[mark*N+x]===2){clash=['first-exterior-second-inside',x,y];break}}
    const joint=[...new Set([...A.ps,...B.ps.map(y=>add(y,t))])];
    let merged=clash?{ps:joint,bad:null,steps:[]}:hull(joint,z=>raw[mark*N+z]===2?['first-original-exterior',z]:raw[g*N+sub(z,t)]===2?['second-original-exterior',z,sub(z,t)]:null,true);
    if(!clash&&!merged.bad)continue;found={family:key,first:mark,second:g,shift:t,original_first_points:points[mark],extra_positive_joins:A.steps,second_positive_joins:B.steps,common_first_points:common.slice(0,test===-2?4:3),equality_reason:test===-2?'four':assigned(test)<0?'forbidden-sum':'noncollinear',mismatch_axis:test===-2?-1:test,clash,combined_steps:merged.steps,consequence:merged.bad};
    if(merged.ps.length>=28)found.twenty_eight_union=merged.ps.slice(0,28);
   }
  }if(found)witnesses.push(found);
 }return {mark,unexcluded_candidates:eligible.size,tried,simultaneously_enlarged_plane_pairs:pairsChecked,common_new_points_requiring_equalities:generatedTwice,already_forced_by_one_sided_filter:previouslyForced,new_tentative_equalities:aligned,witnesses}
}
function checkCrossProofs(packet,raw,base,mask,premise){
 const seen=new Set,stats={exterior:0,overfull:0,first_steps:0,second_steps:0,joined_steps:0};
 for(let p of packet.witnesses){
  const h=p.family,d=Math.floor(h/N),s=h%N,L=new Map(base),A=raw.subarray(p.first*N,(p.first+1)*N),B=raw.subarray(p.second*N,(p.second+1)*N),t=p.shift;
  if(seen.has(h)||fam(d,s)!==h||s===d||s===neg[d])throw Error('duplicate or malformed proposed family');seen.add(h);for(let a of [d,rep(add(d,s)),rep(sub(d,s))]){let j=a*N+s;if((mask[j>>3]>>(j&7))&1||L.has(a)&&L.get(a)!==s)throw Error('precluded hypothesis');L.set(a,s)}
  const collect=row=>{let set=new Set;for(let i=0;i<N;i++)if(row[i]===1)set.add(i);return set};
  let P=collect(A),Q=collect(B);if([...P].join()!==p.original_first_points.join())throw Error('source positive list');
  function steps(S,arr){for(let [x,y,z] of arr){if(!S.has(x)||!S.has(y)||x===y||S.has(z)||z<0||z>=N)throw Error('invalid positive step');let u=add(x,add(y,z));for(let a of [rep(sub(x,y)),rep(sub(y,z)),rep(sub(z,x))])if(L.get(a)!==u)throw Error('false signed line');S.add(z)}}
  steps(P,p.extra_positive_joins);steps(Q,p.second_positive_joins||[]);stats.first_steps+=p.extra_positive_joins.length;stats.second_steps+=(p.second_positive_joins||[]).length;
  const z=p.common_first_points;if(new Set(z).size!==z.length||z.some(x=>!P.has(x)||!Q.has(sub(x,t))))throw Error('false common point');
  if(z.length===3){let [x,y,w]=z,axis=p.mismatch_axis;if(![rep(sub(x,y)),rep(sub(y,w)),rep(sub(w,x))].includes(axis)||!((L.has(axis)&&L.get(axis)!==add(x,add(y,w)))||blocked(premise,axis,add(x,add(y,w)))))throw Error('not proved noncollinear')}
  else if(z.length!==4)throw Error('needs four or a nonlinear triple');
  if(p.equality_reason==='forbidden-sum'&&!p.noncollinearity_proof){const total=z.reduce(add,0);p.noncollinearity_proof={kind:'prior-absolute',family:h,h:fam(p.mismatch_axis,total)};}
  let joint=new Set([...P,...[...Q].map(x=>add(x,t))]);steps(joint,p.combined_steps||[]);stats.joined_steps+=(p.combined_steps||[]).length;
  if(p.clash){let [reason,x,y]=p.clash;if(sub(x,t)!==y)throw Error('wrong coordinates');if(reason==='first-inside-second-exterior'){if(!P.has(x)||B[y]!==2)throw Error('no conflict')}else if(reason==='first-exterior-second-inside'){if(A[x]!==2||!Q.has(y))throw Error('no conflict')}else throw Error('unknown clash');stats.exterior++}
  else if(p.consequence?.[0]==='first-original-exterior'){let x=p.consequence[1];if(A[x]!==2||!joint.has(x))throw Error('no initial exterior');stats.exterior++}
  else if(p.consequence?.[0]==='second-original-exterior'){let [,x,y]=p.consequence;if(sub(x,t)!==y||B[y]!==2||!joint.has(x))throw Error('no translated exterior');stats.exterior++}
  else if(p.twenty_eight_union){let pts=new Set(p.twenty_eight_union);if(pts.size!==28||[...pts].some(x=>!joint.has(x)))throw Error('not 28 distinct');stats.overfull++}
  else throw Error('no terminal');
 }
 return {count:seen.size,stats,normalized_keys:[...seen].sort((a,b)=>a-b)}
}
const [mode,markText,earlierPath,out]=process.argv.slice(2);
const m=Number(markText);
if(!['one-sided','two-sided','combined'].includes(mode)||!Number.isInteger(m)||m<0||m>=3481||!earlierPath||!out)throw Error('usage: node translated-singletons.mjs one-sided|two-sided|combined MARK earlier-keys-or-resume.json result.json');
const physical=new Uint8Array(N*3481);
for(const k of [0,1150,2300,3450]){let o=read(path.join(corpus,'short-domain','bare-physical-flags-'+k+'.json')),x=inflateSync(Buffer.from(o.flags_zlib_base64,'base64'));if(o.plane_start!==k||x.length!==N*o.planes||sha256(x)!==o.sha256)throw Error('raw flag digest');physical.set(x,N*k)}
const overlay=read(path.join(corpus,'nonvector-plane-1/conditional-39/native-host-check/marked-635162/bare-physical-class-4586-overlay.json'));
if(sha256(physical)!==overlay.baseline_sha256)throw Error('prior byte digest');
for(const i of overlay.new_exterior_indices){if(physical[i])throw Error('nonzero original flag');physical[i]=2}
if(sha256(physical)!=='6118b3248ead3ff9804931b764cefa738409f2d417ba3339c8508da0816971ea')throw Error('bare flag digest');
const flags=read(path.join(root,'absolute-complete-3481.json')),mask=inflateSync(Buffer.from(flags.bitmask_zlib_base64,'base64'));
if(sha256(mask)!=='9fea842a67b5f8cd5791457c6a0046531d5f0d4fa423295d68f4411d58844cc6')throw Error('wrong complete preceding mask');
const immutablePremises=mask.slice();
const signs=original(read(path.join(corpus,'short-domain/direct-census.json')).sample_record);
const input=read(earlierPath);
const prior=Array.isArray(input)?input:input.previous_global_keys;
const handled=Array.isArray(input)?[]:input.previous_pair_anchors;
if(!Array.isArray(prior)||!Array.isArray(handled)||new Set(prior).size!==prior.length||new Set(handled).size!==handled.length||handled.some(x=>!Number.isInteger(x)||x<0||x>=3481))throw Error('bad earlier key or partner list');
let added=0;
function block(keys){for(const key of keys){const d=Math.floor(key/N),s=key%N;if(key!==fam(d,s)||key<=0||key>=N*N)throw Error('noncanonical prior');for(let a of new Set([d,rep(add(d,s)),rep(sub(d,s))])){const j=a*N+s;if(mask[j>>3]&(1<<(j&7)))throw Error('already in existing signed mask');mask[j>>3]|=1<<(j&7);added++}}}
block(prior);let r;
if(mode==='combined'){
 const before=sha256(mask),one=translationContacts(physical,signs,mask,m,0,10000000,immutablePremises);
 const a=checkCrossProofs(one,physical,signs,mask,immutablePremises);block(a.normalized_keys);
 const middle=sha256(mask),two=twoChangingPlanes(physical,signs,mask,m,[],handled,immutablePremises);
 const b=checkCrossProofs(two,physical,signs,mask,immutablePremises);block(b.normalized_keys);
 r={mark:m,previous_pair_anchors:handled,start_sha256:before,one_sided:one,one_sided_audit:a,two_sided_starts_sha256:middle,two_sided:two,two_sided_audit:b,global_final_sha256:sha256(mask),global_count:653133+added};
}else{
 r=mode==='one-sided'?translationContacts(physical,signs,mask,m,0,10000000,immutablePremises):twoChangingPlanes(physical,signs,mask,m,[],handled,immutablePremises);
 r.replay=checkCrossProofs(r,physical,signs,mask,immutablePremises);
}
fs.writeFileSync(out,JSON.stringify(r)+'\n',{flag:'wx'});
