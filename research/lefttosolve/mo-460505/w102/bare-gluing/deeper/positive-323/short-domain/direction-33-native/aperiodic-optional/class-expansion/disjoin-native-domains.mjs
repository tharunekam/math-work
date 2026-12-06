import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {readFileSync} from 'node:fs';
import {pathToFileURL} from 'node:url';
import {local153} from './signed-native-after-153.mjs';
import {enumerateMarkedOrbits} from './all-marks-signed-projection.mjs';
import {inputs} from '../search-optional.mjs';

export function disjoinedMarkedCeiling(g,catalogue,bank,worlds,prior,enumerate) {
  const {N,rep,opp,add,sub}=g;
  const {marks,lines}=enumerate(g,catalogue);
  const bySupport=Array.from({length:36},()=>new Map());
  for(const row of bank) {
    if(marks[row.support].some(d=>!row.space.includes(d))) throw Error('Marked support mismatch');
    bySupport[row.support].set(row.id,row);
  }
  const open=[],closed=[];
  for(const world of worlds) {
    const domain=bySupport.map((known,s)=>{
      const ids=world.domains[s]??[...known.keys()];
      if(new Set(ids).size!==ids.length) throw Error('Duplicate signed host identifier');
      return ids.filter(id=>known.has(id));
    });
    if(domain[19].length!==1||domain[19][0]!==world.native) throw Error('Wrong secondary assignment');
    const empty=domain.findIndex(ids=>!ids.length);
    if(empty>=0){closed.push([world.original,empty]);continue;}
    open.push({world,domain});
  }
  if(!open.length) return {closed,open:[],fully_excluded:true};
  const words=Math.ceil(open.length/32);
  // The bit for world i says a row on this compulsory support can carry this signed orbit.
  const exists=Array.from({length:words},()=>Array.from({length:36},()=>new Map()));
  const fixed=Array.from({length:words},()=>new Map());
  const worldMask=Array.from({length:words},(_,w)=>{
    const rem=open.length-32*w;return rem>=32?0xffffffff:2**rem-1;
  });
  const intersections=[];
  for(const [i,{world,domain}] of open.entries()) {
    const w=i>>>5,bit=1<<(i&31),values=fixed[w];
    for(const [axis,total] of bySupport[19].get(world.native).cells) {
      const key=axis*N+total;values.set(key,(values.get(key)||0)|bit);
      const all=-(axis+1);values.set(all,(values.get(all)||0)|bit);
    }
    const sizes=[];
    for(let s=0;s<36;s++) {
      const set=exists[w][s];sizes.push(domain[s].length);
      for(const id of domain[s]) for(const [d,t] of bySupport[s].get(id).cells) {
        if(!t||d!==Math.min(d,rep[add(d,t)],rep[sub(d,t)])) continue;
        const key=N*d+t;set.set(key,(set.get(key)||0)|bit);
      }
    }
    intersections.push(sizes);
  }
  const mask=prior.slice(),delta=[],grades={single_support:0,distinct_worlds:0,secondary_signed_value:0};
  const pop=n=>{n-=n>>>1&0x55555555;n=(n&0x33333333)+(n>>>2&0x33333333);return ((n+(n>>>4)&0x0f0f0f0f)*0x01010101)>>>24;};
  for(const {dirs,marks:owners} of lines.values()) for(const hole of dirs) {
    const axes=dirs.filter(d=>d!==hole); // the source supplies ascending axes
    for(const t of [hole,opp[hole]]) {
      if(axes.every(d=>{const v=N*d+t;return prior[v>>>3]&(1<<(v&7));})) continue;
      const key=N*axes[0]+t,owner=[...owners];let someBefore=false,someAfter=false;
      for(let w=0;w<words;w++) {
        let possible=worldMask[w];for(const s of owner) possible&=exists[w][s].get(key)||0;
        if(!possible)continue;someBefore=true;
        for(const d of axes) possible&=~(fixed[w].get(-(d+1))||0)|(fixed[w].get(d*N+t)||0);
        if(possible){someAfter=true;break;}
      }
      if(someAfter)continue;
      let grade='secondary_signed_value';
      if(!someBefore) grade=owner.some(s=>exists.every(group=>!group[s].get(key)))?'single_support':'distinct_worlds';
      grades[grade]++;
      delta.push([axes[0],t]);
      for(const d of axes){const v=N*d+t;mask[v>>>3]|=1<<(v&7);}
    }
  }
  let added=0;for(let i=0;i<mask.length;i++) added+=pop(mask[i]^prior[i]);
  return {open:open.map(r=>r.world.original),closed,intersections,grades,delta,added,mask};
}

if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href) {
  const doc=JSON.parse(readFileSync(process.argv[2],'utf8')),k=doc.primary;
  const sourcePath=ref=>new URL(ref,import.meta.url);
  const bytes=ref=>readFileSync(sourcePath(ref));
  const sha=b=>createHash('sha256').update(b).digest('hex');
  const manifest=JSON.parse(bytes(doc.partition_path));
  assert.equal(sha(bytes(doc.partition_path)),doc.partition_sha256);
  const alternatives=manifest.primary_models.find(m=>m.primary===k).unclassified;
  assert.deepEqual(doc.sources.map(s=>[s.original,s.native]),alternatives.map(a=>a.slice(0,2)));
  const E=inputs(k),g={...E.G,F:3481,D:E.baseDefects},state=local153(k,g);
  assert.equal(sha(state.mask),doc.prior_sha256);
  const catalogue=JSON.parse(bytes('../../fixed-host-quotient.json')).catalogue;
  const worlds=doc.sources.map(s=>{
    const domains=Array(36).fill(null);domains[19]=[s.native];
    if(!s.root_path)return {...s,domains};
    const raw=bytes(s.root_path);assert.equal(sha(raw),s.root_sha256);
    const root=JSON.parse(raw);assert.deepEqual([root.primary,root.original_case,...root.native],[k,s.original,19,s.native]);
    assert.equal(root.receipt.status,'bounded');return {...s,domains:root.receipt.remaining_all_options};
  });
  const out=disjoinedMarkedCeiling(g,catalogue,state.bank,worlds,state.mask,enumerateMarkedOrbits);
  assert.deepEqual(out.closed,doc.closed);assert.deepEqual(out.open,doc.open);
  assert.deepEqual(out.grades,doc.grades);assert.equal(out.added,doc.added);
  assert.deepEqual(out.delta,doc.new_representatives);assert.equal(sha(out.mask),doc.sha256);
  console.log(JSON.stringify({primary:k,originals:worlds.length,new_signed_cells:out.added,sha256:sha(out.mask)}));
}
