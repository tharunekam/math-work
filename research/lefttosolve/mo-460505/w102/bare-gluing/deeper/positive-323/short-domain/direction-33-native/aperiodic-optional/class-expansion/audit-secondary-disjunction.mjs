import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {pathToFileURL} from 'node:url';
import {local153} from './signed-native-after-153.mjs';
import {inputs} from '../search-optional.mjs';
export function checkSingleSupportWitnesses(g,cat,bank,worlds,prior,receipt) {
  const {N,rep,add,sub}=g;
  const span=(x,y)=>{
    const xs=[0,x,add(x,x)],ys=[0,y,add(y,y)],out=new Set();
    for(const a of xs)for(const b of ys){const c=add(a,b);if(c)out.add(rep[c]);}
    if(out.size!==4)throw Error('Expected independent vectors in a two-dimensional subspace');
    return [...out].sort((a,b)=>a-b);
  };
  const native=cat.specification.map(tri=>{
    const points=tri.map((r,i)=>3*cat.rows[r].reduce((a,d)=>3*a+d,0)+(cat.phases[r]+Number(i===2))%3);
    return span(sub(points[1],points[0]),sub(points[2],points[0]));
  });
  const retained=Array.from({length:36},()=>new Set());
  for(const w of worlds)for(let s=0;s<36;s++){
    const options=w.domains[s]??bank.filter(r=>r.support===s).map(r=>r.id);
    for(const id of options)retained[s].add(id);
  }
  const rows=Array.from({length:36},()=>[]);
  for(const row of bank)if(retained[row.support].has(row.id))rows[row.support].push(row);
  if(rows.some(options=>!options.length))throw Error('Empty mandatory domain');
  const values=rows.map(opts=>{
    const found=new Set();for(const row of opts)for(const [d,t] of row.cells)found.add(N*d+t);
    return found;
  });
  const mask=prior.slice(),witnesses=[];
  for(const [d,t] of receipt.new_representatives){
    const all=span(d,t),axes=all.filter(x=>x!==rep[t]);
    if(axes.length!==3||axes[0]!==d)throw Error('Bad signed long orbit');
    const witness=native.findIndex((line,s)=>line.some(x=>all.includes(x))&&axes.every(x=>!values[s].has(N*x+t)));
    if(witness<0)throw Error('The disjoint-domain conclusion lacks a common excluding native support');
    let fresh=0;for(const x of axes){const n=N*x+t;if(!(mask[n>>>3]>>(n&7)&1))fresh++;mask[n>>>3]|=1<<(n&7);}
    if(!fresh)throw Error('Duplicate or prior complete negative');
    witnesses.push([d,t,witness,fresh]);
  }
  if(witnesses.reduce((s,r)=>s+r[3],0)!==receipt.added)throw Error('Fresh cell count');
  return {witnesses,mask};
}

if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
  const dig=b=>createHash('sha256').update(b).digest('hex');
  const read=p=>readFileSync(new URL(p,import.meta.url));
  const masks=[],old=[];
  for(const k of [1660,1664]){
    const receipt=JSON.parse(read('./after-153/secondary-disjunction-'+k+'-190.json'));
    const partition=read(receipt.partition_path);assert.equal(dig(partition),receipt.partition_sha256);
    const expected=JSON.parse(partition).primary_models.find(m=>m.primary===k).unclassified;
    assert.deepEqual(receipt.sources.map(s=>[s.original,s.native]),expected.map(a=>a.slice(0,2)));
    const worlds=receipt.sources.map(s=>{
      const domains=Array(36).fill(null);domains[19]=[s.native];
      if(!s.root_path)return {...s,domains};
      const raw=read(s.root_path);assert.equal(dig(raw),s.root_sha256);const r=JSON.parse(raw);
      assert.deepEqual([r.primary,r.original_case,...r.native],[k,s.original,19,s.native]);assert.equal(r.receipt.status,'bounded');
      return {...s,domains:r.receipt.remaining_all_options};
    });
    const e=inputs(k),g={...e.G,D:e.baseDefects,F:3481},state=local153(k,g);
    assert.equal(dig(state.mask),receipt.prior_sha256);
    const {mask,witnesses}=checkSingleSupportWitnesses(g,JSON.parse(read('../../fixed-host-quotient.json')).catalogue,state.bank,worlds,state.mask,receipt);
    assert.equal(dig(mask),receipt.sha256);masks.push(mask);old.push(state.mask);
    console.log(JSON.stringify({primary:k,common_support_witnesses:witnesses.length,new_signed_cells:receipt.added,sha256:dig(mask)}));
  }
  const both=Buffer.from(masks[0].map((b,i)=>b&masks[1][i]));
  const prior=Buffer.from(old[0].map((b,i)=>b&old[1][i]));
  const bit=b=>b.toString(2).replaceAll('0','').length;
  const cells=both.reduce((n,b)=>n+bit(b),0),added=both.reduce((n,b,i)=>n+bit(b^prior[i]),0);
  console.log(JSON.stringify({common:cells,new_common:added,sha256:dig(both)}));
}
