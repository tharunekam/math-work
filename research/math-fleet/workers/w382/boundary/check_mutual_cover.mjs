/** Verify the 35-progression cover and independently enumerate all compatible physical pairs. */
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {readFileSync} from 'node:fs';
import {physicalWords} from '../census/physical_words.mjs';
import {numericTriple} from './prefix_maxima.mjs';
import {symmetricCore} from './symmetric_half_pruning.mjs';

const read=path=>readFileSync(new URL(path,import.meta.url));
const hash=bytes=>createHash('sha256').update(bytes).digest('hex');

function checkMutual(core,hash) {
  const {words,available,inside}=core;
  const n=words.length,size=2**22;
  const offset=new Uint32Array(size+1), order=new Uint32Array(n);
  for(const e of inside)offset[e+1]++;
  for(let i=0;i<size;i++)offset[i+1]+=offset[i];
  const next=offset.slice(0,-1);
  for(let i=0;i<n;i++)order[next[inside[i]]++]=i;
  const pos=new Uint32Array(n),low=new Int32Array(n),high=new Int32Array(n);
  for(let i=0;i<n;i++){low[i]=words[i]|0;high[i]=Math.floor(words[i]/2**32);}
  const lines=[];
  for(let end=45;end<90;end++)for(let d=1;3*d<=end;d++){
    const a=end-3*d,b=end-2*d,c=end-d;
    if(b>=45||c<45)continue;
    function pair(x,y){return [(x<32?1<<x:0)|(y<32?1<<y:0),(x>=32?1<<(x-32):0)|(y>=32?1<<(y-32):0)];}
    const [l,h]=pair(a,b),[rl,rh]=pair(89-c,89-end);
    lines.push({a,d,l,h,rl,rh,end});
  }
  const active=new Uint16Array(lines.length),hist=Array(90).fill(0);
  let forward=0,both=0,unique=0,diagonal=0,maximum=0,clashes=0,touched=0;
  const sample=[],bad=[],parts=[],capacity=4096,buf=new Uint8Array(capacity*20),dv=new DataView(buf.buffer);
  let filled=0;
  function save(w,u,row){
    const k=20*filled;dv.setBigUint64(k,BigInt(w),true);dv.setBigUint64(k+8,BigInt(u),true);
    dv.setUint16(k+16,row.a,true);dv.setUint16(k+18,row.d,true);
    if(++filled===capacity){parts.push(hash(buf));filled=0;}
  }
  for(let i=0;i<n;i++){
    const a=available[i], e=inside[i];
    let cnt=0,len=-1;
    function inspect(begin,end){
      forward+=end-begin;
      for(let k=begin;k<end;k++){
        const j=order[k];
        if((e&available[j])!==e)continue;
        both++;cnt++;pos[j]=1;
        if(j<i)continue;
        unique++;if(j===i)diagonal++;
        if(len===-1){
          len=0;
          for(let t=0;t<lines.length;t++){
            const row=lines[t];
            if((low[i]&row.l)===row.l && (high[i]&row.h)===row.h)active[len++]=t;
          }
        }
        let witness=null;
        for(let p=0;p<len;p++){
          const row=lines[active[p]];
          if((low[j]&row.rl)===row.rl && (high[j]&row.rh)===row.rh){witness=row;break;}
        }
        if(!witness){if(bad.length<8)bad.push([words[i],words[j]]);continue;}
        clashes++;hist[witness.end]++;
        if(sample.length<12)sample.push([words[i],words[j],witness.a,witness.d]);
        save(words[i],words[j],witness);
      }
    }
    function scan(start,width){
      const begin=offset[start],finish=offset[start+width];
      if(begin===finish)return;
      if((a&(width-1))===width-1){inspect(begin,finish);return;}
      const half=width/2;
      scan(start,half);
      if(a&half)scan(start+half,half);
    }
    scan(0,size);
    if(cnt)touched++;
    maximum=Math.max(maximum,cnt);
  }
  if(filled)parts.push(hash(buf.subarray(0,20*filled)));
  if(both!==2*unique-diagonal||pos.reduce((s,x)=>s+x,0)!==touched)throw Error('asymmetric pair multiplicities');
  return {fixed_core:n,forward,mutual_ordered:both,mutual_unordered:unique,diagonal,
     participating:touched,max_mutual_degree:maximum,exact_crossing_witnesses:clashes,open_unordered:unique-clashes,
     witness_order:'left ascending, right inward mask ascending, right within mask ascending; least last site then step',
     witnesses_per_digest:capacity,sha256_chunks:parts,earliest_end:hist,samples:sample,open_examples:bad};
}

const record=JSON.parse(read('matrix/central-compatibility/mutual-cover-21.json'));
const original=read('crossing-residuals21.tsv');
assert.equal(hash(original),record.original_domain_sha256);
const domain=original.toString('ascii').trim().split('\n').map(line=>line.split(' ').slice(0,2).map(Number));
const counts=record.covers.map(()=>0);
const privateRows=new Set();
function active(w,i){return Boolean((BigInt(w)>>BigInt(i))&1n);}
for(const [left,right] of domain){
  const hits=[];
  for(const [j,{start,step}] of record.covers.entries()){
    assert(step>0 && start>=0 && start+step<45 && start+2*step>=45 && start+3*step<90);
    if(active(left,start) && active(left,start+step) && active(right,89-start-2*step) && active(right,89-start-3*step))hits.push(j);
  }
  assert(hits.length>0);
  counts[hits[0]]++;
  if(hits.length===1){
    const j=hits[0],pair=record.covers[j].private_pair;
    if(pair[0]===left && pair[1]===right)privateRows.add(j);
  }
}
assert.equal(privateRows.size,35);
assert.deepEqual(counts,record.covers.map(r=>r.first_covered));
if(process.argv.includes('--enumerate')){
  const core=symmetricCore(physicalWords,numericTriple(),21);
  const actual=checkMutual(core,hash);
  assert.deepEqual(actual,record.independent_pair_enumeration);
  assert.equal(actual.exact_crossing_witnesses,domain.length);
}
console.log(JSON.stringify({physical_pairs:domain.length,progressions:counts.length,private_witnesses:privateRows.size}));
