import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {inflateSync} from 'node:zlib';
import {generateNativeFragments} from './generate-native-fragments.mjs';

function screenSelfIntersections(spec,ext,old,bits,selected,restricted,F){
 const n=2187,constraints=spec.certified_nonshort,plus=new Int16Array(n*n),rep=new Int16Array(n),opp=new Int16Array(n),diff=new Int16Array(n*n);
 for(let i=0;i<n;i++)for(let j=0;j<n;j++)plus[i*n+j]=3*plus[(i/3|0)*n+(j/3|0)]+(i+j)%3;
 const add=(a,b)=>plus[a*n+b];for(let i=0;i<n;i++){opp[i]=add(i,i);rep[i]=Math.min(i,opp[i]);}
 for(let i=0;i<n;i++)for(let j=0;j<n;j++)diff[i*n+j]=add(i,opp[j]);const sub=(a,b)=>diff[a*n+b],native=new Int16Array(n).fill(-1),no=new Uint8Array(n);
 for(const d of constraints)no[d]=1;
 const cat=spec.catalogue,encode=v=>v.reduce((a,b)=>3*a+b,0);native[1]=0;
 const axes=(d,t)=>[...new Set([d,rep[add(d,t)],rep[sub(d,t)]])];
 for(const [i,j,k]of cat.specification){const pts=[[i,0],[j,0],[k,1]].map(([v,w])=>encode(cat.rows[v].concat((cat.phases[v]+w)%3)));const s=pts.reduce(add,0);for(const a of pts)for(const b of pts)if(a!==b)native[rep[sub(a,b)]]=s;}
 for(let d=1;d<n;d++)if(native[d]>0){no[d]=1;no[rep[native[d]]]=1;}
 const base=ext.required,known=new Set(base),excluded=new Set(ext.proven_outside),imp=Array.from({length:n},()=>[]);
 for(const row of old.replay_all)if(row.terminal===null)imp[row.point]=row.points.filter(x=>!known.has(x)&&x!==row.point);
 const hasMask=(d,t)=>{const k=d*n+t;return !!(bits[k>>3]&(1<<(k%8)));};
 const tripleKey=(a,b,c)=>{const i=sub(b,a),j=sub(c,a);return Math.min(i,j)*n+Math.max(i,j);};
 const ix=new Map();for(let id=0;id<F.length;id++){const H=F[id][1];for(let k=2;k<H.length;k++)for(let j=1;j<k;j++)for(let i=0;i<j;i++){
 const a=H[i],b=H[j],c=H[k];for(const [x,y,z]of [[a,b,c],[b,a,c],[c,a,b]]){const key=tripleKey(x,y,z);if(!ix.has(key))ix.set(key,[]);ix.get(key).push(id*n+x);}}}
 const all=[];
 for(const seed of selected){
 const eligible=restricted[seed];
 for(const t0 of eligible){
  const D=native.slice(),ns=no.slice(),pts=[...base],P=new Set(pts),periods=new Set(),doneFragments=new Set(),actions=[];let end=null,changed=true;
  const have=(x,why)=>{if(P.has(x))return;pts.push(x);P.add(x);changed=true;actions.push(why);if(excluded.has(x))end=['outside',x];else if(P.size>27)end=['size',P.size];};
  function refusal(d,t){
    if(t===d||t===opp[d])return ['degenerate',d,t];
    if(t&&D[rep[t]]===0)return ['short-hole',rep[t],t];
    for(const a of axes(d,t)){if(D[a]>=0&&D[a]!==t)return ['assigned',a,D[a],t];if(t===0&&ns[a])return ['nonshort',a];if(hasMask(a,t))return ['forbidden',a,t];}return null;
  }
  function impose(d,t){for(const a of axes(d,t)){if(D[a]!==t)changed=true;D[a]=t;if(t)ns[a]=1;}if(t)ns[rep[t]]=1;}
  const baseline=refusal(seed,t0);if(baseline){all.push({d:seed,t:t0,end:['prior',baseline],actions:[]});continue;}impose(seed,t0);
  for(let it=0;changed&&!end;it++){
   if(it>=2000)throw Error('closure round count');changed=false;
   for(let i=0;i<pts.length&&!end;i++){const a=pts[i];for(const z of imp[a]){have(z,['point',a,z]);if(end)break;}
     for(let j=0;j<i&&!end;j++){const b=pts[j],d=rep[sub(a,b)],t=D[d];if(t>=0){const q=sub(t,add(a,b));have(q,['join',a,b,q]);}}
   }
   if(end)break;
   for(const d of periods){for(const x of [...pts])for(const h of [d,opp[d]]){const z=add(x,h);have(z,['translate',d,x,z]);if(end)break;}if(end)break;}
   if(end)break;
   for(let k=2;k<pts.length&&!end;k++)for(let j=1;j<k&&!end;j++)for(let i=0;i<j&&!end;i++){
    const x=pts[i],y=pts[j],z=pts[k],e=rep[sub(x,y)],s=add(x,add(y,z)),bad=refusal(e,s);
    for(const encoded of ix.get(tripleKey(x,y,z))||[]){
     const id=encoded/n|0,h=sub(x,encoded%n),key=id*n+h;if(doneFragments.has(key))continue;
     const H=F[id][1].map(a=>add(h,a)),shared=H.filter(a=>P.has(a));if(shared.length<3)throw Error('translation lookup');
     const w=H.find(a=>excluded.has(a));
     if(shared.length>=4||bad){
       if(w!==undefined){end=['distinct-fragment',id,h,shared.length>=4?shared.slice(0,4):[x,y,z],shared.length>=4?['four']:bad,w];break;}
       doneFragments.add(key);if(shared.length===H.length)continue;
       const support=shared.length>=4?shared.slice(0,4):[x,y,z],reason=shared.length>=4?['four']:bad;
       for(const a of H)if(!P.has(a)){have(a,['glue-point',id,h,support,reason,a]);if(end)break;}
     }else if(w!==undefined&&axes(e,s).some(d=>D[d]!==s)){
       actions.push(['separate-fragment',id,h,[x,y,z],e,s,w]);impose(e,s);
     }
     if(end)break;
    }
   }
   if(end)break;
   const groups=new Map();for(let i=1;i<pts.length;i++)for(let j=0;j<i;j++){const x=pts[i],y=pts[j],v=sub(x,y),d=rep[v];if(!groups.has(d))groups.set(d,[]);groups.get(d).push(v===d?x:y);}
   for(const [d,G]of groups){
    if(G.length<3||periods.has(d))continue;
    const w=G.slice(0,G.length>=4?4:3),[x,y,z]=w,e=rep[sub(x,y)],s=add(x,add(y,z)),badLine=w.length===4?['four']:refusal(e,s);
    let badPeriod=refusal(d,0);
    if(!badPeriod&&periods.size)badPeriod=['other-period',[...periods][0]];
    if(!badPeriod){const larger=new Set(pts);for(const a of pts){larger.add(add(a,d));larger.add(sub(a,d));}
      if(larger.size>27)badPeriod=['size',larger.size];else for(const a of larger)if(excluded.has(a)){badPeriod=['outside',a];break;}}
    if(badLine&&badPeriod){end=['intersection',d,w,badLine,badPeriod];break;}
    if(badLine){actions.push(['period',d,w,badLine]);periods.add(d);impose(d,0);changed=true;}
    else if(badPeriod&&axes(e,s).some(k=>D[k]!==s)){actions.push(['forced-line',d,w,e,s,badPeriod]);impose(e,s);}
   }
  }
  all.push({d:seed,t:t0,end,actions,newFacts:end?[]:Array.from(D.keys()).filter(i=>D[i]!==native[i]&&!axes(seed,t0).includes(i)).map(i=>[i,D[i]]),size:pts.length});
 }
 }
 return all;
}

function checkIntersectionEvidence(spec, ext, history, banned, F, documents) {
 const n=2187, coordinates=Array.from({length:n},(_,x)=>{const q=[];for(let i=0;i<7;i++){q.push(x%3);x=Math.floor(x/3);}return q;});
 const plus=(x,y)=>{let r=0;for(let i=6;i>=0;i--)r=r*3+(coordinates[x][i]+coordinates[y][i])%3;return r;},opp=x=>plus(x,x),minus=(x,y)=>plus(x,opp(y)),rep=x=>Math.min(x,opp(x)),sm=(x,y,z)=>plus(x,plus(y,z));
 const invariant=(ok,why)=>{if(!ok)throw Error(why);};
 const table=new Map([[1,0]]),cat=spec.catalogue,at=(i,h)=>cat.rows[i].concat((cat.phases[i]+h)%3).reduce((a,b)=>a*3+b,0);
 for(const [i,j,k]of cat.specification){const v=[at(i,0),at(j,0),at(k,1)],s=sm(...v);for(const a of v)for(const b of v)if(a!==b){const d=rep(minus(a,b));invariant(!table.has(d)||table.get(d)===s,'native signed disagreement');table.set(d,s);}}
 const outside=new Set(ext.proven_outside),root=ext.required,arrows=new Map(history.replay_all.filter(r=>!r.terminal).map(r=>[r.point,new Set(r.points)])),checked=new Set(),count={};
 const ensureNative=id=>{if(checked.has(id))return;const [seed,claimed]=F[id],pts=new Set(seed),work=[...pts];invariant(pts.size===3,'invalid native seed');
    for(let j=1;j<work.length;j++)for(let i=0;i<j;i++){const a=work[i],b=work[j],d=rep(minus(a,b));if(!table.has(d))continue;const z=minus(table.get(d),plus(a,b));if(!pts.has(z)){pts.add(z);work.push(z);}}
    invariant(pts.size===claimed.length&&claimed.every(x=>pts.has(x)),'native fragment did not regenerate');checked.add(id);};
 for(const doc of documents){
  const d0=doc.d,t0=doc.t,D=new Map(table),ns=new Set(spec.certified_nonshort),P=new Set(root),periods=new Set();
  for(const [d,s]of D)if(s){ns.add(d);ns.add(rep(s));}
  function arms(d,t){const a=d,b=0,c=minus(t,plus(a,b));return new Set([rep(minus(a,b)),rep(minus(a,c)),rep(minus(b,c))]);}
  function blocked(d,t,w){if(!w)return false;const k=w[0],r=w[1],s=w[2],set=arms(d,t);
    if(k==='degenerate')return r===d&&s===t&&(t===d||t===opp(d));
    if(k==='short-hole')return t!==0&&s===t&&r===rep(t)&&D.get(r)===0;
    if(!set.has(r))return false;
    if(k==='assigned')return D.has(r)&&D.get(r)===s&&s!==t&&w[3]===t;
    if(k==='nonshort')return t===0&&ns.has(r);
    if(k==='forbidden'){const h=r*n+t;return s===t&&!!(banned[h>>3]&(1<<(h%8)));}
    return false;
  }
  function put(d,t){for(const u of arms(d,t)){invariant(!D.has(u)||D.get(u)===t,'conflicting inferred assignment');D.set(u,t);if(t)ns.add(u);}if(t)ns.add(rep(t));}
  function nonlinear(v,w){invariant(new Set(v).size===v.length&&v.length>=3&&v.every(x=>P.has(x)),'missing marked points');
     return w[0]==='four'?v.length>=4:v.length===3&&blocked(rep(minus(v[0],v[1])),sm(...v),w);}
  function noPeriod(d,w){if(w[0]==='other-period')return periods.has(w[1])&&w[1]!==d;
     if(w[0]==='outside'||w[0]==='size'){const copy=new Set(P);for(const x of P){copy.add(plus(x,d));copy.add(minus(x,d));}
       return w[0]==='outside'?outside.has(w[1])&&copy.has(w[1]):copy.size===w[1]&&copy.size>27;}
     return blocked(d,0,w);}
  function inCommon(d,shared){return d===rep(d)&&new Set(shared).size===shared.length&&shared.every(x=>P.has(x)&&P.has(minus(x,d)));}
  function located(id,h,shared){ensureNative(id);const f=new Set(F[id][1].map(x=>plus(h,x)));invariant(new Set(shared).size===shared.length&&shared.every(x=>f.has(x)&&P.has(x)),'fragment intersection mismatch');return f;}
  if(doc.end?.[0]==='prior'){invariant(blocked(d0,t0,doc.end[1]),'invalid prior exclusion');continue;}
  put(d0,t0);
  for(const op of doc.actions){
    const [k,a,b,c,d,e,f]=op;count[k]=(count[k]||0)+1;let z;
    if(k==='join'){invariant(a!==b&&P.has(a)&&P.has(b)&&D.get(rep(minus(a,b)))===sm(a,b,c),'physical join failed');z=c;}
    else if(k==='point'){invariant(P.has(a)&&arrows.get(a)?.has(b),'point implication failed');z=b;}
    else if(k==='translate'){invariant(periods.has(a)&&P.has(b)&&(c===plus(b,a)||c===minus(b,a)),'period addition failed');z=c;}
    else if(k==='period'){invariant(inCommon(a,b)&&nonlinear(b,c),'invalid period');periods.add(a);put(a,0);}
    else if(k==='forced-line'){invariant(inCommon(a,b)&&b.length===3&&c===rep(minus(b[0],b[1]))&&d===sm(...b)&&noPeriod(a,e),'self-intersection did not force line');put(c,d);}
    else if(k==='glue-point'){const F0=located(a,b,c);invariant(nonlinear(c,d)&&F0.has(e),'invalid fragment gluing');z=e;}
    else if(k==='separate-fragment'){const F0=located(a,b,c);invariant(c.length===3&&F0.has(f)&&outside.has(f)&&d===rep(minus(c[0],c[1]))&&e===sm(...c),'invalid forced shared line');put(d,e);}
    else throw Error('unknown action');
    if(z!==undefined){invariant(!P.has(z),'redundant proof point');P.add(z);}
  }
  if(doc.end){const [k,a,b,c,d,e]=doc.end;
    if(k==='outside')invariant(P.has(a)&&outside.has(a),'missing exterior point');
    else if(k==='size')invariant(P.size===a&&a>27,'no oversized plane');
    else if(k==='intersection')invariant(inCommon(a,b)&&nonlinear(b,c)&&noPeriod(a,d),'no self-translate contradiction');
    else if(k==='distinct-fragment'){const F0=located(a,b,c);invariant(F0.has(e)&&outside.has(e)&&nonlinear(c,d),'no physical fragment conflict');}
    else throw Error('invalid endpoint');
  }else {for(const [d,t]of doc.newFacts)invariant(!table.has(d)&&D.get(d)===t,'conditional assignment not deduced');}
  invariant(P.size===doc.size,'incorrect final marked point count');
 }
 return {cases:documents.length,independently_regenerated_native_fragments:checked.size,proof_actions:count};
}

const path='research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323';const p=path+'/nonvector-plane-1',q=path+'/short-domain';
const read=x=>JSON.parse(readFileSync(x)),hash=b=>createHash('sha256').update(b).digest('hex');
const spec=read(p+'/conditional-39/signed-input-39.json'),outside=read(q+'/p1-verified-outside-520.json'),first=read(p+'/first-census.json');
const bytes=inflateSync(Buffer.from(first.data,'base64'));assert.equal(hash(bytes),first.sha256);const history=JSON.parse(bytes);
const prior=read(p+'/native-pair-census/all-eighteen.json'),out=read(p+'/native-pair-census/native-intersections.json');
const masks=Buffer.alloc(Math.ceil(2187*2187/8));
for(const f of ['nonvector','bose','pencil','symmetric','implication','conditional'].map(n=>n+'-forbidden-sums.json').concat('signed-singleton-union.json')){
 const j=read(q+'/'+f),b=inflateSync(Buffer.from(j.bitmask_zlib_base64,'base64'));assert.equal(hash(b),j.bitmask_sha256);assert.equal(b.length,masks.length);for(let i=0;i<b.length;i++)masks[i]|=b[i];}
const addCell=(d,t)=>{const k=d*2187+t;masks[k>>3]|=1<<(k%8);};for(const a of [750,778,806])addCell(a,28);for(const cert of prior.new_certificates)for(const a of cert.axes)addCell(a,cert.t);for(const a of [901,1011,1367])addCell(a,709);
const bits=((x)=>{let z=0;for(;x;x&=x-1)z++;return z;});assert.equal(masks.reduce((a,b)=>a+bits(b),0),out.old_baseline_cells);
const fragments=generateNativeFragments(spec.catalogue,5).fragments;assert.equal(fragments.length,out.native_fragment_count);
const scope=Object.fromEntries(prior.partitions.map(d=>[d.direction,d.surviving]));
const checked=checkIntersectionEvidence(spec,outside,history,masks,fragments,out.certificates);for(const [k,v]of Object.entries(checked))assert.deepEqual(v,out.certificate_statistics[k]);
const actual=screenSelfIntersections(spec,outside,history,masks,prior.partitions.map(x=>x.direction),scope,fragments);
assert.equal(actual.length,out.root_pair_sums);assert.deepEqual(actual.filter(x=>x.end||x.newFacts.length),out.certificates);
const sum=(x,y)=>x||y?(x+y)%3+3*sum(Math.floor(x/3),Math.floor(y/3)):0,rep=x=>Math.min(x,sum(x,x));
const arms=(d,t)=>[...new Set([d,rep(sum(d,t)),rep(sum(d,sum(t,t)))])].sort((a,b)=>a-b);
const projected=new Map();for(const x of actual)if(x.end&&x.end[0]!=='prior'){const a=arms(x.d,x.t)[0];projected.set(a*2187+x.t,[a,x.t]);}
assert.deepEqual([...projected.values()],out.unique_new_forbidden_orbits);for(const [d,t]of projected.values())for(const a of arms(d,t))addCell(a,t);
assert.equal(masks.reduce((a,b)=>a+bits(b),0),out.combined_forbidden_cells);console.log(JSON.stringify(checked));
