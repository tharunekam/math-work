/** Reconstruct complete 21+20 cases on the original 90 positions. */
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {readFileSync} from 'node:fs';
import {fileURLToPath} from 'node:url';
import {numericTriple,popcount} from './prefix_maxima.mjs';
import {crossingRules} from './screen_prefixes.mjs';
import {exactCap23,tailBans} from './raw_split.mjs';
import {lateRows,tailProof,validateTail} from './verify_tail.mjs';
import {witnesses} from './right_witnesses.mjs';

function censusByTail(population,maxima,cap23,emit,start=0,stop=2**22) {
  const full=2**23-1, base=[], cut=Array.from({length:23},()=>[]);
  for(let d=1;3*d<45;d++)for(let a=0;a+3*d<45;a++){
    const end=a+3*d;
    if(end<22)continue;
    let left=0,right=0;
    for(const i of [a,a+d,a+2*d]) { if(i<22)left|=1<<i; else right|=1<<(i-22); }
    if(!right)base.push([left,1<<(end-22)]);
    else cut[a+2*d-22].push([left,right,1<<(end-22)]);
  }
  const rev11=new Uint16Array(2048);
  for(let i=1;i<2048;i++)rev11[i]=(rev11[i>>1]>>1)|((i&1)<<10);
  const reverse22=m=>(rev11[m&2047]<<11)|rev11[m>>>11];
  const reverse23=m=>(reverse22(m&((1<<22)-1))<<1)|(m>>>22);
  const stats={prefixes:0,physical_words:0,recursive_states:0};
  for(let high=start;high<stop;high++){
    const q=reverse22(high);
    if(maxima[q]<population)continue;
    stats.prefixes++;
    let available=full;
    for(const [required,ban] of base)if((q&required)===required)available&=~ban;
    const rules=cut.map(entries=>entries.filter(([l])=>(q&l)===l));
    const highPart=high*2**23;
    function visit(rem,chosen,k) {
      stats.recursive_states++;
      if(!k){emit(highPart+reverse23(chosen));stats.physical_words++;return;}
      if(cap23[rem]<k)return;
      const bit=rem&-rem,index=31-Math.clz32(bit),next=chosen|bit,off=rem^bit;
      visit(off,chosen,k);
      let allowed=off;
      for(const [,required,ban] of rules[index])if((next&required)===required)allowed&=~ban;
      visit(allowed,next,k-1);
    }
    visit(available,0,population-popcount(q));
  }
  return stats;
}
function makeSplitSearch(maxima, threshold, exact23, record) {
  const full=2**22-1, fullTail=2**23-1, ban=numericTriple(), geometric=crossingRules(22);
  const sizes=new Uint8Array(full+1), possible=new Uint8Array(full+1);
  for(let q=0;q<=full;q++){sizes[q]=popcount(q);possible[q]=maxima[q]>=threshold?1:0;}
  for(let b=1;b<=full;b*=2)for(let j=0;j<=full;j+=2*b)for(let v=j+b;v<j+b*2;v++)possible[v]|=possible[v-b];
  const cache=new Map();
  const counts={left_words:0, shapes:0, candidate_early:0, compatible_67:0, left_compatible_67:0,
    tail_bound_survivors:0,left_tail_survivors:0, tail_deletion_nodes:0, tail_bounds:0, largest_tree:0};
  function options(open) {
    let old=cache.get(open);
    if(old!==undefined)return old;
    let a=[];
    for(let q=open;q;q=(q-1)&open)if(maxima[q]>=threshold)a.push(q);
    old=Uint32Array.from(a);
    if(cache.size>=65536)cache.clear();
    cache.set(open,old);counts.shapes++;
    return old;
  }
  function firstMaximum(available, need) {
    let w=available;
    if(exact23[w]<need)return -1;
    for(let bits=w;bits;bits&=bits-1){const b=bits&-bits;if(exact23[w^b]>=need)w^=b;}
    if(popcount(w)!==need)throw Error('maximum thinning did not reach target');
    return w;
  }
  function tailTree(w,q,tail,need) {
    const earlier=BigInt(w)|(BigInt(q)<<45n), root=BigInt(tail),capBits=(1n<<23n)-1n;
    const seen=new Map(),trace=[];
    function visit(mask){
      if(seen.has(mask))return;
      const t=firstMaximum(mask,need);
      if(t<0){trace.push([mask]);counts.tail_bounds++;}
      else {
        const sites=earlier|(BigInt(t)<<67n);
        let best=null;
        for(let d=1n;3n*d<90n;d++){
          const tests=sites & (sites>>d) & (sites>>(2n*d)) & (sites>>(3n*d));
          for(let x=tests;x;x&=x-1n){
            const first=x&(-x), all=first|(first<<d)|(first<<(2n*d))|(first<<(3n*d));
            const forced=Number((all>>67n)&capBits), length=popcount(forced);
            if(!length)throw Error('early filter permitted a progression');
            if(!best||length<best.length){
              best={a:first.toString(2).length-1,d:Number(d),forced,length};
              if(length===1)break;
            }
          }
          if(best?.length===1)break;
        }
        if(!best)throw Error('41-site counterexample '+[w,q,t]);
        for(let bits=best.forced;bits;bits&=bits-1)visit(mask^(bits&-bits));
        trace.push([mask,best.a,best.d]);
      }
      seen.set(mask,trace.length-1);
    }
    visit(Number(root));
    counts.largest_tree=Math.max(counts.largest_tree,trace.length);
    counts.tail_deletion_nodes+=trace.length;
    return trace;
  }
  function left(w) {
    counts.left_words++;
    const open=full^ban(w);
    if(!possible[open])return;
    const opts=options(open),lo=w|0,hi=Math.floor(w/2**32);
    const edges=[];
    for(const [l,h,r] of geometric)if((lo&l)===l&&(hi&h)===h&&(open&r)===r)edges.push(r);
    const previous=counts.compatible_67, prevKept=counts.tail_bound_survivors;
    counts.candidate_early+=opts.length;
    nextQ: for(const q of opts){
      for(const edge of edges)if((q&edge)===edge)continue nextQ;
      counts.compatible_67++;
      const need=threshold-sizes[q],available=fullTail^tailBans(w,q);
      if(exact23[available]<need)continue;
      counts.tail_bound_survivors++;
      const trace=tailTree(w,q,available,need);
      record(w,q,available,need,trace);
    }
    if(counts.compatible_67!==previous)counts.left_compatible_67++;
    if(counts.tail_bound_survivors!==prevKept)counts.left_tail_survivors++;
  }
  return {left,counts};
}
function independentCap23(maxima) {
  const size=2**23, byDeletion=new Uint8Array(size);
  let freeWords=0;
  for(let word=0;word<size;word++){
    let progression=0;
    for(let d=1;3*d<23;d++){
      const starts=word&(word>>>d)&(word>>>(2*d))&(word>>>(3*d));
      if(starts){const bit=starts&-starts;progression=bit|(bit<<d)|(bit<<(2*d))|(bit<<(3*d));break;}
    }
    if(!progression){byDeletion[word]=popcount(word);freeWords++;}
    else{
      let best=0;
      for(let bits=progression;bits;bits&=bits-1)best=Math.max(best,byDeletion[word^(bits&-bits)]);
      byDeletion[word]=best;
    }
    if(byDeletion[word]!==maxima[word])throw Error('independent capacity mismatch '+word);
  }
  return {masks:size,freeWords,maximum:byDeletion[size-1]};
}

function verifySplitRecord(w,q,root,need,records,threshold,caps) {
  const before=BigInt(w)|(BigInt(q)<<45n),full=(1n<<23n)-1n;
  if(popcount(q)+need!==threshold)throw Error('incorrect tail demand');
  let banned=0n;
  for(let d=1n;3n*d<90n;d++){
    if(before&(before>>d)&(before>>(2n*d))&(before>>(3n*d)))throw Error('first 67 already contain a progression');
    banned|=(before<<d)&(before<<(2n*d))&(before<<(3n*d));
  }
  if(BigInt(root)!==(full^((banned>>67n)&full)))throw Error('wrong terminal availability');
  const solved=new Set();
  for(const row of records){
    const [m,a,d]=row;
    if(!Number.isInteger(m)||m<0||m>Number(full)||solved.has(m))throw Error('invalid tail vertex');
    if(row.length===1){if(caps[m]>=need)throw Error('nonterminal leaf');}
    else{
      if(row.length!==3||!Number.isInteger(a)||!Number.isInteger(d)||a<0||d<=0||a+3*d<67||a+3*d>=90)
        throw Error('invalid physical progression');
      for(let j=a;j<=a+3*d;j+=d){
        if(j<67){if(!(before&(1n<<BigInt(j))))throw Error('absent physical source');}
        else{const bit=2**(j-67);if(!(m&bit)||!solved.has(m-bit))throw Error('missing tail child');}
      }
    }
    solved.add(m);
  }
  if(records.at(-1)?.[0]!==root)throw Error('incorrect physical root');
}

export {censusByTail, makeSplitSearch, independentCap23, verifySplitRecord};

if (process.argv[1] === fileURLToPath(import.meta.url)) {
  const read = name => readFileSync(new URL(name,import.meta.url));
  const plan = JSON.parse(read('tail21/manifest.json'));
  if(process.argv[2]==='geometry'){
    const rows=lateRows();
    let cases=0,nodes=0;
    for(const part of plan.blocks){
      const raw=part.file===null ? Buffer.alloc(0) : read('tail21/'+part.file);
      assert.equal(createHash('sha256').update(raw).digest('hex'),part.sha256);
      const records=raw.toString('utf8').trim().split('\n').filter(Boolean).map(JSON.parse);
      assert.equal(records.length,part.geometry.roots);
      for(const [w,q,m,need,forest] of records){
        const board=BigInt(w)|(BigInt(q)<<45n);
        let banned=0n;
        for(let d=1n;3n*d<90n;d++){
          assert.equal(board&(board>>d)&(board>>(2n*d))&(board>>(3n*d)),0n);
          banned|=(board<<d)&(board<<(2n*d))&(board<<(3n*d));
        }
        assert.equal(popcount(w|0)+popcount(Math.floor(w/2**32)),21);
        assert.equal(need,20-popcount(q));
        assert.equal(m,(2**23-1)^Number((banned>>67n)&((1n<<23n)-1n)));
        validateTail(w,q,m,need,forest,rows);
        cases++;nodes+=forest.length;
      }
    }
    assert.equal(cases,plan.totals.geometry.roots);
    assert.equal(nodes,plan.totals.geometry.nodes);
    console.log(JSON.stringify({physical_prefix_cases:cases,geometric_nodes:nodes}));
  } else {
    const {maxima} = witnesses(), cap = exactCap23(), rows = lateRows();
    assert.deepEqual(independentCap23(cap),plan.capacity);
    const requested = process.argv[2] === undefined ? null : Number(process.argv[2]);
    if(requested!==null)assert(Number.isInteger(requested) && plan.blocks.some(v=>v.block===requested));
    for(const block of plan.blocks){
      if(requested!==null && requested!==block.block)continue;
      const expected = block.file === null ? Buffer.alloc(0) : read('tail21/'+block.file);
      assert.equal(expected.length, block.bytes);
      assert.equal(createHash('sha256').update(expected).digest('hex'),block.sha256);
      const lines = expected.toString('utf8').trim().split('\n').filter(Boolean);
      const input = createHash('sha256'), wordBytes=Buffer.alloc(8);
      let used=0;
      const physical={roots:0,nodes:0,leaves:0,splits:0,packing_rows:0,largest:0};
      const scan = makeSplitSearch(maxima,20,cap,(w,q,m,n,trace)=>{
        verifySplitRecord(w,q,m,n,trace,20,cap);
        const forest=tailProof(w,q,m,n,rows);
        validateTail(w,q,m,n,forest,rows);
        assert.equal(JSON.stringify([w,q,m,n,forest]),lines[used++]);
        physical.roots++;physical.nodes+=forest.length;
        physical.largest=Math.max(physical.largest,forest.length);
        for(const entry of forest)if(entry[1]===0){physical.leaves++;physical.packing_rows+=entry.length-2;}
          else physical.splits++;
      });
      const census=censusByTail(21,maxima,cap,w=>{
        wordBytes.writeBigUInt64LE(BigInt(w));input.update(wordBytes);scan.left(w);
      },block.first_high,block.stop_high);
      assert.equal(input.digest('hex'),block.original_masks.sha256);
      assert.equal(census.physical_words,block.original_masks.masks);
      assert.deepEqual(census,block.census);
      assert.deepEqual(scan.counts,block.closed);
      assert.deepEqual(physical,block.geometry);
      assert.equal(used,lines.length);
      console.log(JSON.stringify({block:block.block,left_words:census.physical_words,geometric_cases:used,full_tail_proof:true}));
    }
  }
}
