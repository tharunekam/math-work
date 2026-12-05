// Necessary constraints on a 27-point marked plane given the complete signed mask.
export function engine(root, physical, implications, model, mask, {periods: usePeriods = false, partition = false, exactTail = false, exterior = false, packing = false} = {}) {
  const n = 2187;
  const add = new Int16Array(n * n), neg = new Int16Array(n), rep = new Int16Array(n);
  for (let x = 0; x < n; x++) for (let y = 0; y < n; y++) {
    add[x * n + y] = (x + y) % 3 + 3 * add[Math.floor(x / 3) * n + Math.floor(y / 3)];
  }
  const plus = (x, y) => add[x * n + y];
  for (let x = 0; x < n; x++) { neg[x] = plus(x, x); rep[x] = Math.min(x, neg[x]); }
  const minus = (x, y) => plus(x, neg[y]);
  const axis = (x, y) => rep[minus(x, y)];
  const banned = (d, t) => (mask[(n * d + t) >> 3] >> ((n * d + t) & 7)) & 1;
  const signed = new Int16Array(n).fill(-1);
  const nonshort = new Uint8Array(n);
  for (const d of root.certified_nonshort) nonshort[d] = 1;
  const checkSet = (D, d, s) => {
    if (D[d] >= 0 && D[d] !== s) throw Error('Incompatible fixed signed table.');
    D[d] = s;
  };
  checkSet(signed, 1, 0);
  const {rows, phases, specification} = root.catalogue;
  const encode = v => v.reduce((a, b) => 3 * a + b, 0);
  for (const [i, j, k] of specification) {
    const p = [[i, 0], [j, 0], [k, 1]].map(([a, e]) => encode([...rows[a], (phases[a] + e) % 3]));
    const t = plus(p[0], plus(p[1], p[2]));
    for (let i = 1; i < 3; i++) for (let j = 0; j < i; j++) checkSet(signed, axis(p[i], p[j]), t);
  }
  for (const [d, t] of model.signed_native_table) checkSet(signed, d, t);
  if (physical.dir != null && (physical.dir !== 1334 || signed[1334]!==physical.t)) throw Error('The native table disagrees with the verified physical signed direction.');
  for (let d = 1; d < n; d++) if (signed[d] > 0) { nonshort[d] = 1; nonshort[rep[signed[d]]] = 1; }
  const base = physical.base.points.slice();
  const live = physical.records.filter(r => r.terminal === null);
  const cascade = new Map(live.map(r => [r.point, [...new Set([...r.points, ...(implications[r.point] || [])])]]));
  const original = [...new Set([...base, ...live.map(r => r.point)])].sort((a,b) => a-b);
  function completePointSet(points, inside, state, legal, allowed, domains, extraRequirements) {
    const missing=27-points.length;
    if(missing<0 || missing>7) throw Error('Unexpected exact-tail size.');
    const extras=original.filter(x=>!inside[x]&&allowed[x]),nExtra=extras.length;
    let count=1;
    for(let i=1;i<=missing;i++)count=count*(nExtra+1-i)/i;
    if(count>15000)return null;
    const proposed=[];
    function choose(current,start) {
      if(current.length===missing){proposed.push(current.slice());return;}
      for(let i=start;i<=nExtra-(missing-current.length);i++){
        current.push(extras[i]);choose(current,i+1);current.pop();
      }
    }
    choose([],0);
    const forcing=[];
    for(const options of domains.values()) {
      const extras=[...options.values()];
      if(!extras.some(xs=>!xs.length))forcing.push(extras);
    }
    const viable=[];
    for(const added of proposed) {
      if(added.some(x=>(extraRequirements.get(x)||[]).some(y=>!added.includes(y))) ||
          forcing.some(options=>!options.some(xs=>xs.every(x=>added.includes(x)))))continue;
      for(const x of added)inside[x]=1;
      const target=[...points,...added], groups=new Map();
      let possible=true;
      for(let i=1;i<27&&possible;i++)for(let j=0;j<i;j++){
        const a=target[i],b=target[j],d=axis(a,b),p=plus(a,b);
        if(state[d]>=0&&!inside[minus(state[d],p)]){possible=false;break;}
        if(!groups.has(d))groups.set(d,[]);
        groups.get(d).push(p);
      }
      const magnitude=d=>groups.get(d)?.length||0;
      if(possible)for(const [d,ps] of groups){
        if(ps.length>3 && ps.length!==27){possible=false;break;}
        if(state[d]>0 && (magnitude(rep[plus(d,state[d])])!==ps.length ||
            magnitude(rep[minus(d,state[d])])!==ps.length)){possible=false;break;}
      }
      if(possible)for(const [d,ps] of groups){
        if(state[d]>=0)continue;
        let supported=false;
        for(const z of target) {
          const t=plus(z,ps[0]);
          if(!legal(d,t) || (t && (magnitude(rep[plus(d,t)])!==ps.length ||
               magnitude(rep[minus(d,t)])!==ps.length)))continue;
          if(ps.every(p=>inside[minus(t,p)])){supported=true;break;}
        }
        if(!supported){possible=false;break;}
      }
      for(const x of added)inside[x]=0;
      if(possible)viable.push(added);
    }
    return viable;
  }
  function check(optional, allowed, append = [], assumptions = [], nativeScreen = null, exposeFrame = false) {
    if(exterior)allowed=allowed.slice();
    const state = signed.slice();
    const inside = new Uint8Array(n), points = [];
    let terminal, nativeResult;
    const nativeDomains=new Map();
    function point(x) {
      if (inside[x] || terminal) return;
      if (!allowed[x]) { terminal = ['outside', x]; return; }
      inside[x] = 1; points.push(x);
      if (points.length > 27) terminal = ['capacity', x];
    }
    for (const x of [...base, ...append]) point(x);
    if (optional !== null) point(optional);
    function legal(d, t) {
      if (t === d || t === neg[d] || (t && state[rep[t]] === 0) || (!t && nonshort[d])) return false;
      for (const a of [d, rep[plus(d, t)], rep[minus(d, t)]]) {
        if ((state[a] >= 0 && state[a] !== t) || banned(a, t) || (nativeDomains.has(a) && !nativeDomains.get(a).has(t))) return false;
      }
      return true;
    }
    function enforce(d,t) {
      if (!legal(d,t)) {terminal=['incompatible-orbit',d,t];return false;}
      let fresh=false;
      for(const a of [d,rep[plus(d,t)],rep[minus(d,t)]]) if(state[a]<0) {state[a]=t;fresh=true;}
      return fresh;
    }
    for(const [d,t] of assumptions) if(!terminal) enforce(d,t);
    let changed = true, passes = 0, partnerDeletions = 0, best = null;
    const periods=new Set(),extraRequirements=new Map();
    function propagateExterior(){
      const long=new Uint8Array(nonshort);
      for(let d=1;d<n;d++)if(state[d]>0){long[d]=1;long[rep[state[d]]]=1;}
      const multiplicity=new Map();
      const forbid=x=>{
        if(!allowed[x])return false;
        if(inside[x]){terminal=['mandatory-exterior',x];return false;}
        allowed[x]=0;
        return true;
      };
      for(let i=1;i<points.length&&!terminal;i++)for(let j=0;j<i&&!terminal;j++){
        const a=points[i],b=points[j],d=axis(a,b),c=neg[plus(a,b)];
        multiplicity.set(d,(multiplicity.get(d)||0)+1);
        if(long[d])forbid(c);
        else if(inside[c] && state[d]<0) {if(enforce(d,0))changed=true;}
      }
      if(terminal)return;
      let again=true;
      while(again&&!terminal){
        again=false;
        for(const [d,count] of multiplicity) {
          if(count<3)continue;
          let possible=!long[d]&&legal(d,0)&&(!periods.size||periods.has(d));
          if(possible){
            const ext=new Set(points);
            for(const x of points){ext.add(plus(x,d));ext.add(minus(x,d));}
            possible=ext.size<=27 && [...ext].every(x=>allowed[x]);
          }
          if(!possible)for(const y of points)
            for(const z of [plus(y,d),minus(y,d)])
              if(!inside[z] && forbid(z))again=true;
        }
        for(const x of original){
          if(!allowed[x])continue;
          const dependencies=cascade.get(x);
          let impossible=(dependencies&&dependencies.some(y=>!allowed[y]))||
            (implications[x]||[]).some(y=>!allowed[y]);
          if(!impossible)for(const a of points) {
            if(x===a)continue;
            const d=axis(x,a),t=state[d];
            if(t>=0&&!allowed[minus(t,plus(x,a))]){impossible=true;break}
          }
          if(impossible && forbid(x))again=true;
          if(terminal)break;
        }
        if(terminal)break;
        if(!packing)continue;
        const remains=27-points.length;
        for(const candidate of original){
          if(inside[candidate] || !allowed[candidate])continue;
          const extras=[];
          let impossible=false;
          const addExtra=x=>{
            if(inside[x]||impossible||extras.includes(x))return;
            if(!allowed[x]||extras.length>=remains){impossible=true;return;}
            extras.push(x);
          };
          addExtra(candidate);
          for(let i=0;i<extras.length&&!impossible;i++){
            const x=extras[i];
            for(const y of cascade.get(x)||[])addExtra(y);
            for(const y of implications[x]||[])addExtra(y);
            for(const a of points){const t=state[axis(a,x)];if(t>=0)addExtra(minus(t,plus(x,a)));}
            for(let j=0;j<i;j++){const a=extras[j],t=state[axis(a,x)];if(t>=0)addExtra(minus(t,plus(x,a)));}
          }
          if(impossible){if(forbid(candidate))again=true;}
          else extraRequirements.set(candidate,extras.filter(x=>x!==candidate));
        }
        if(terminal)break;
        const possible=original.filter(x=>allowed[x]);
        if(possible.length<27){terminal=['admissible-capacity',possible.length];break;}
        if(possible.length===27 && points.length<27){
          for(const x of possible)point(x);
          changed=true;break;
        }
      }
    }
    while (changed && !terminal) {
      passes++; changed = false;
      const oldCount = points.length;
      for (let i = 0; i < points.length && !terminal; i++) {
        const a = points[i];
        for (const y of cascade.get(a) || []) point(y);
        for (const y of implications[a] || []) point(y);
        for (let j = 0; j < i && !terminal; j++) {
          const b = points[j], d = axis(a, b), t = state[d];
          if (t >= 0) point(minus(t, plus(a, b)));
        }
      }
      if (terminal) break;
      if(exterior)propagateExterior();
      if(terminal)break;
      const groups = new Map();
      for (let i = 1; i < points.length; i++) for (let j = 0; j < i; j++) {
        const a=points[i], b=points[j], d=axis(a,b);
        if (state[d] >= 0) continue;
        if (!groups.has(d)) groups.set(d, []);
        groups.get(d).push(plus(a,b));
      }
      const domains = new Map();
      for (const [d, pairSums] of groups) {
        const options = new Map();
        for (const z of original) {
          if (!allowed[z]) continue;
          const t = plus(z, pairSums[0]);
          if (!legal(d,t)) continue;
          const extra = [];
          let ok = true;
          for (const s of pairSums) {
            const x=minus(t,s);
            if (!allowed[x]) { ok=false; break; }
            if (!inside[x] && !extra.includes(x)) extra.push(x);
          }
          if (ok && points.length + extra.length <= 27) options.set(t, extra);
        }
        if (!options.size) {terminal=['domain',d];break;}
        domains.set(d, options);
      }
      if (terminal) break;
      let shrunk = true;
      while (shrunk && !terminal) {
        shrunk = false;
        for (const [d, options] of domains) {
          for (const t of options.keys()) {
            if (!t) continue;
            const side1 = domains.get(rep[plus(d,t)]), side2 = domains.get(rep[minus(d,t)]);
            const hole = domains.get(rep[t]);
            if ((side1 && !side1.has(t)) || (side2 && !side2.has(t)) ||
                (hole && hole.size === 1 && hole.has(0))) {
              options.delete(t); partnerDeletions++; shrunk = true;
            }
          }
          if (!options.size) {terminal=['partner-domain',d];break;}
        }
      }
      if (terminal) break;
      if(usePeriods) {
      const activeNonshort=new Uint8Array(nonshort);
      for(let d=1;d<n;d++)if(state[d]>0){activeNonshort[d]=1;activeNonshort[rep[state[d]]]=1;}
      const overlaps=new Map();
      for(let i=1;i<points.length&&!terminal;i++)for(let j=0;j<i;j++){
        const a=points[i],b=points[j],difference=minus(a,b),d=rep[difference];
        if(inside[neg[plus(a,b)]] && activeNonshort[d]){
          terminal=['nonshort-affine-triple',d,a,b];break;
        }
        if(!overlaps.has(d))overlaps.set(d,[]);
        overlaps.get(d).push(difference===d?a:b);
      }
      if(terminal)break;
      const viable=(d,t)=>legal(d,t) && [d,rep[plus(d,t)],rep[minus(d,t)]].every(axis=>{
        const opts=domains.get(axis);return !opts||opts.has(t);
      });
      for(const [d,tops]of overlaps){
        if(tops.length<3)continue;
        const [x,y,z]=tops, e=axis(x,y),t=plus(x,plus(y,z));
        const linePossible=tops.length===3&&viable(e,t);
        let periodPossible=!activeNonshort[d]&&viable(d,0)&&(!periods.size||periods.has(d));
        const extended=new Set(points);
        if(periodPossible){
          for(const x of points){extended.add(plus(x,d));extended.add(minus(x,d));}
          periodPossible=extended.size<=27&&[...extended].every(x=>allowed[x]);
        }
        if(!linePossible&&!periodPossible){terminal=['translated-intersection',d,tops];break;}
        if(!linePossible){
          periods.add(d);
          if(enforce(d,0))changed=true;
          for(const x of extended)point(x);
        }else if(!periodPossible&&enforce(e,t))changed=true;
        if(terminal)break;
      }
      }
      if(terminal)break;
      best=null;
      if(partition) for(const [d,opts]of domains){
        if(opts.size<2)continue;
        if(!best||opts.size<best[1].length||(opts.size===best[1].length&&d<best[0])){
          best=[d,[...opts.keys()].sort((a,b)=>a-b)];
        }
      }
      for (const [d, options] of domains) {
        if (options.size === 1) {
          const t=options.keys().next().value;
          if (!legal(d,t)) { terminal=['incompatible-singletons',d,t];break; }
          for (const a of [d,rep[plus(d,t)],rep[minus(d,t)]]) {
            if (state[a] < 0) {state[a]=t; changed=true;}
          }
        }
        let intersection;
        for (const extra of options.values()) {
          intersection=intersection===undefined?extra:intersection.filter(x=>extra.includes(x));
          if (!intersection.length) break;
        }
        for (const x of intersection || []) point(x);
        if (terminal) break;
      }
      if (exactTail && !terminal && !changed && oldCount===points.length && points.length>=(packing?20:26)){
        const lasts=completePointSet(points,inside,state,legal,allowed,domains,extraRequirements);
        if(lasts && !lasts.length){terminal=[packing?'exact-completions':'exact-tail',points.length];break;}
        if(lasts)for(const x of lasts[0])if(lasts.every(xs=>xs.includes(x)))point(x);
      }
      if(nativeScreen && !terminal && !changed && oldCount===points.length){
        nativeResult=nativeScreen({points,inside,allowed,state,axis,plus,minus,legal,implications,cascade});
        if(nativeResult.terminal){terminal=nativeResult.terminal;break;}
        for(const [d,values] of nativeResult.restrictions||[]){
          const old=nativeDomains.get(d);
          const next=new Set(old?values.filter(t=>old.has(t)):values);
          if(!next.size){terminal=['native-domain',d];break;}
          if(!old || next.size<old.size){nativeDomains.set(d,next);changed=true;}
          if(next.size===1 && enforce(d,next.values().next().value))changed=true;
          if(terminal)break;
        }
        for(const x of nativeResult.mandatory)point(x);
      }
      if (oldCount !== points.length) changed = true;
    }
    return {...(exposeFrame?{frame:{points,inside,allowed,state,axis,plus,minus,legal,implications,cascade}}:{}),...(nativeResult?{native:nativeResult}:{}),terminal: terminal || null, points, passes, partner_deletions:partnerDeletions,...(partition?{best}:{})};
  }
  return {original, base, check};
}

import {readFileSync, writeFileSync} from 'node:fs';
import {inflateSync} from 'node:zlib';
import {createHash} from 'node:crypto';
import {pathToFileURL} from 'node:url';

const STUDY = 'research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323';
const CASES = STUDY + '/nonvector-plane-1/conditional-39';
const read = path => JSON.parse(readFileSync(path));
const digest = bytes => createHash('sha256').update(bytes).digest('hex');
export const screenRound = (model, engine, root, physical, arrows, mask, given) => {
  const E=engine(root,physical,arrows,model,mask);
  const old=given?given.slice():E.original.slice(), allow=new Uint8Array(2187);
  for (const p of old) allow[p]=1;
  const base=E.check(null,allow);
  if(base.terminal)return {before:old.length,required:base.points,result:'EXCLUDED',base_obstruction:base,excluded:[],remaining:old};
  const excluded=[], required=new Set(base.points);
  const hist={},left=[];
  for(const x of old){
    if(required.has(x)){left.push(x);continue}
    const ans=E.check(x,allow);
    if(ans.terminal){excluded.push([x,ans.terminal]);hist[ans.terminal[0]]=(hist[ans.terminal[0]]||0)+1}
    else left.push(x);
  }
  return {before:old.length,required:base.points,base_partner_deletions:base.partner_deletions,result:left.length<27?'EXCLUDED':excluded.length?'REDUCED':'STABLE_RELAXATION',excluded,obstructions:hist,remaining:left}
};

export function loadCaseInputs(id) {
  const root=read(CASES+'/signed-input-39.json');
  const arrows=read(CASES+'/conditional-39-implications.json');
  const previous=read(CASES+'/hosted/first-pass/sum-62.json');
  const prior=inflateSync(Buffer.from(previous.physical_zlib_base64,'base64'));
  if (digest(prior)!=='09a9aa9bf495fc70ef8a2a7ef24c6d88bf315b86f3fda69d6eb2578188bee4c2' ||
      previous.physical_replay.rejections!==252) throw Error('Unexpected predecessor.');
  const physical=JSON.parse(prior);
  const bank=read(STUDY+'/template-bank/joint-independent/global-cap/native-1334-seven.json');
  const models=bank.groups.find(g=>g.signed_sum===62).rows;
  if(models.map(m=>m.signed_id).sort((a,b)=>a-b).join()!=='1379,1380,2748')throw Error('Native rows changed.');
  const model=models.find(m=>m.signed_id===id);
  if(!model)throw Error('Expected one of the three registered D(1334)=62 native tables.');
  const source=read(STUDY+'/global-vector-hosts/absolute-signed-635162.json');
  const mask=inflateSync(Buffer.from(source.bitmask_zlib_base64,'base64'));
  if(mask.length!==597872||digest(mask)!=='9ffb917eb0bcf1aff0ee780e3f70d4eb902c348fd32c468a21c00a896f6af4ad')throw Error('Wrong universal mask.');
  return {root,physical,arrows,model,mask,source,previous};
}

export function classify(id) {
  const {root,physical,arrows,model,mask,source,previous}=loadCaseInputs(id);
  let remaining=null;
  const rounds=[];
  // Each nonterminal round deletes a point of the 406-point initial list.
  for (;;) {
    const r=screenRound(model,engine,root,physical,arrows,mask,remaining);
    rounds.push(r);
    if (r.result!=='REDUCED') break;
    if (r.remaining.length>=r.before) throw Error('Nondecreasing update.');
    remaining=r.remaining;
  }
  return {specimen:323,marked_plane:1,required_member:39,direction:1334,sum:62,native_id:id,
    source_mask_sha256:source.bitmask_sha256,predecessor_physical_sha256:previous.physical_sha256,
    initial_admissible_points:406,rounds,conclusion:rounds.at(-1).result,ambient_solution:false};
}
if(process.argv[1] && import.meta.url===pathToFileURL(process.argv[1]).href){
  const [id,path]=process.argv.slice(2);
  if(!id||!path) throw Error('Usage: node partner-domains.mjs NATIVE_TABLE OUTPUT.json');
  const result=classify(Number(id));
  writeFileSync(path,JSON.stringify(result,null,2)+'\n');
  console.log(JSON.stringify({id:result.native_id,result:result.conclusion,
    remaining:result.rounds.at(-1).remaining.length,rounds:result.rounds.length}));
}
