import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { readFileSync } from 'node:fs';
import { fileURLToPath } from 'node:url';
import { physicalWords } from '../census/physical_words.mjs';
import { numericTriple, popcount } from './prefix_maxima.mjs';
import { exactCap23 } from './raw_split.mjs';
import { independentCap23 } from './close_tails.mjs';
import { lateRows, tailProof, validateTail } from './verify_tail.mjs';

/** Extend the selected sites one at a time and remove every later point
 * that would complete an original four-term arithmetic progression.
 * The two bounds concern only the remaining 22-site and 23-site blocks.
 */
function dynamicMiddle(population, cap, record) {
  const threshold=41-population, full=2**22-1, lateFull=2**23-1, ban=numericTriple();
  const skeleton=Array.from({length:22},(_,j)=>{
    const third=45+j, rows=[];
    for(let d=1;2*d<=third&&third+d<90;d++){
      let lo=0,hi=0,early=0;
      for(const p of [third-2*d,third-d]){
        if(p<32)lo|=1<<p;
        else if(p<45)hi|=1<<(p-32);
        else early|=1<<(p-45);
      }
      const last=third+d;
      rows.push([lo,hi,early,last<67?1<<(last-45):0,last>=67?1<<(last-67):0]);
    }
    return rows;
  });
  const stats={physical_left:0,states:0,pruned:0,unresolved_root_pairs:0,distinct_left:0,largest_search:0};
  const tables=Array.from({length:22},()=>[]);
  const fixedE=new Int32Array(22),fixedT=new Int32Array(22);
  function check(word) {
    stats.physical_left++;
    const open=full^ban(word),lo=word|0,hi=Math.floor(word/2**32);
    if(cap[open]+14<threshold){stats.states++;stats.pruned++;stats.largest_search=Math.max(stats.largest_search,1);return;}
    for(let bits=open;bits;bits&=bits-1){
      const j=31-Math.clz32(bits&-bits), live=tables[j];
      live.length=0;let eb=0,tb=0;
      for(const row of skeleton[j]){
        const [l,h,e,em,tm]=row;
        if((lo&l)!==l||(hi&h)!==h||(open&e)!==e)continue;
        if(!e){eb|=em;tb|=tm;}
        else live.push(row);
      }
      fixedE[j]=eb;fixedT[j]=tb;
    }
    let visited=0;const before=stats.unresolved_root_pairs;
    function visit(q,rem,tail,k) {
      visited++;
      if(cap[rem]+cap[tail]<k){stats.pruned++;return;}
      if(!rem){
        stats.unresolved_root_pairs++;
        record(word,q,tail,k);
        return;
      }
      const bit=rem&-rem,j=31-Math.clz32(bit),off=rem^bit,chosen=q|bit;
      visit(q,off,tail,k);
      let eb=fixedE[j],tb=fixedT[j];
      for(const row of tables[j])if((chosen&row[2])===row[2]){eb|=row[3];tb|=row[4];}
      visit(chosen,off&~eb,tail&~tb,k-1);
    }
    visit(0,open,lateFull,threshold);
    stats.states+=visited;stats.largest_search=Math.max(stats.largest_search,visited);
    if(stats.unresolved_root_pairs!==before)stats.distinct_left++;
  }
  return {check,stats};
}

const read = name => readFileSync(new URL(name, import.meta.url));
const digest = raw => createHash('sha256').update(raw).digest('hex');

function checkGeometry(left, middle, tail, demand, population, forest, rows) {
  const first = BigInt(left) | (BigInt(middle) << 45n);
  const low23 = (1n << 23n)-1n;
  let forbidden = 0n;
  for (let d = 1n; 3n*d < 90n; d++) {
    assert.equal(first & (first >> d) & (first >> (2n*d)) & (first >> (3n*d)), 0n);
    forbidden |= (first << d) & (first << (2n*d)) & (first << (3n*d));
  }
  assert.equal(tail, Number(low23 ^ ((forbidden >> 67n) & low23)));
  assert.equal(popcount(left|0)+popcount(Math.floor(left/2**32)), population);
  assert.equal(popcount(middle)+demand+population, 41);
  validateTail(left,middle,tail,demand,forest,rows);
}

function replay(population) {
  assert([21,22].includes(population));
  const plan = JSON.parse(read('dynamic/manifest.json'));
  const cap = exactCap23(), rows = lateRows();
  assert.deepEqual(independentCap23(cap),plan.capacity);
  if (population === 22) {
    const stored = read('tail22-19.jsonl').toString('utf8').trimEnd().split('\n').map(JSON.parse);
    const expected = new Map(stored.map(record => [record[0]+','+record[1],record]));
    assert.equal(expected.size,stored.length);
    const scan = dynamicMiddle(22,cap,(w,q,m,k) => {
      const key = w+','+q;
      const record = expected.get(key);
      assert.deepEqual(record.slice(0,4),[w,q,m,k]);
      checkGeometry(w,q,m,k,22,record[4],rows);
      expected.delete(key);
    });
    physicalWords(22,scan.check);
    assert.equal(expected.size,0);
    assert.deepEqual(scan.stats,plan.population22.search);
    console.log(JSON.stringify(scan.stats));
    return;
  }
  let index = 0, seen = 0, outputs, scan;
  function next() {
    const part = plan.parts[index], raw = read('dynamic/'+part.file);
    assert.equal(raw.length,part.bytes);
    assert.equal(digest(raw),part.sha256);
    const lines = raw.toString('utf8').trimEnd().split('\n');
    outputs = 0;
    scan = dynamicMiddle(21,cap,(w,q,m,k) => {
      const forest = tailProof(w,q,m,k,rows);
      checkGeometry(w,q,m,k,21,forest,rows);
      assert.equal(JSON.stringify([w,q,m,k,forest]),lines[outputs++]);
    });
  }
  next();
  physicalWords(21,word => {
    scan.check(word);
    const part = plan.parts[index];
    if (++seen === part.source.stop) {
      assert.equal(outputs,part.search.unresolved_root_pairs);
      assert.deepEqual(scan.stats,part.search);
      console.log(JSON.stringify({part:index,...scan.stats}));
      if (++index < plan.parts.length) next();
    }
  });
  assert.equal(index,plan.parts.length);
}

export { dynamicMiddle };
if (process.argv[1] === fileURLToPath(import.meta.url)) replay(Number(process.argv[2]));
