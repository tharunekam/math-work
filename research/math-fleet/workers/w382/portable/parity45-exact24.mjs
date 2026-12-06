/** Classify every free 24-point subset of the 45-site interval through its parity split.
 * A maximum matching of physical pair exclusions partitions the moving sites into
 * pairs and singletons. An occupied pair has exactly two choices. The transpose
 * checks all choices in parallel. A second reader enumerates the actual words.
 */
import assert from 'node:assert/strict';
import {readFileSync, writeFileSync} from 'node:fs';

function population(mask) {
  let count = 0;
  for (let bits = mask; bits; bits &= bits - 1) count++;
  return count;
}

function validMasks(width, size) {
  const masks = [];
  function visit(word, start, remaining) {
    if (remaining === 0) {
      for (let d = 1; 3 * d < width; d++) {
        if (word & (word >>> d) & (word >>> (2*d)) & (word >>> (3*d))) return;
      }
      masks.push(word);
      return;
    }
    for (let i = start; i <= width - remaining; i++) {
      visit(word | (1 << i), i + 1, remaining - 1);
    }
  }
  visit(0, 0, size);
  return masks;
}

function parityGraph(fixed, parity) {
  const width = parity === 0 ? 22 : 23;
  const neighbors = new Uint32Array(width);
  for (let start = 0; start < 45; start++) {
    for (let step = 1; start + 3 * step < 45; step += 2) {
      const anchored = [], moving = [];
      for (let term = 0; term < 4; term++) {
        const site = start + term * step;
        ((site % 2 === parity) ? anchored : moving).push(Math.floor(site / 2));
      }
      if (anchored.every(i => fixed & (1 << i))) {
        const [a, b] = moving;
        neighbors[a] |= 1 << b;
        neighbors[b] |= 1 << a;
      }
    }
  }
  return neighbors;
}

/** Mixed odd-step progressions become pair exclusions after one parity is fixed.
 * Progressions contained in the moving parity remain four-point exclusions.
 * Each certificate either uses disjoint exclusions or branches on the omitted site.
 */
function rowCodes(fixed, parity) {
  const codes = new Map();
  for (let start = 0; start < 45; start++) {
    for (let step = 1; start + 3 * step < 45; step++) {
      let demand = 0, moving = 0;
      for (let term = 0; term < 4; term++) {
        const site = start + term * step;
        const bit = 1 << Math.floor(site / 2);
        if ((site & 1) === parity) demand |= bit;
        else moving |= bit;
      }
      if (moving && (fixed & demand) === demand && !codes.has(moving)) {
        codes.set(moving, 16 * start + step);
      }
    }
  }
  return codes;
}


function maximumPairs(graph) {
  const owner = Array(graph.length).fill(-1);
  function augment(i, seen) {
    for (let bits=graph[i]; bits; bits &= bits-1) {
      const j=31-Math.clz32(bits & -bits);
      if (seen[j]) continue;
      seen[j]=true;
      if (owner[j]<0 || augment(owner[j],seen)) {
        owner[j]=i;
        return true;
      }
    }
    return false;
  }
  for(let i=0;i<graph.length;i+=2) augment(i,[]);
  return owner.flatMap((i,j)=>i<0?[]:[[i,j]]);
}

function reversedWord(w, n) {
  let v=0;
  for(let i=0;i<n;i++)v = 2*v+((w>>>i)&1);
  return v;
}
function exactOmissions(n,k) {
  const ws=[];
  function visit(start,left,word) {
    if(!left){ws.push(word);return;}
    for(let i=start;i<=n-left;i++)visit(i+1,left-1,word+(1<<i));
  }
  visit(0,k,0);
  return ws;
}
function transpose(n) {
  const width=2**n, domain=(1n<<BigInt(width))-1n;
  return Array.from({length:n},(_,j)=>{
    const len=2**j, pattern=((1n<<BigInt(len))-1n)<<BigInt(len);
    return pattern*(domain/((1n<<BigInt(2*len))-1n));
  });
}
function physicalMask(w, p) {
  let part=0;
  for(let j=p;j<45;j+=2)if(Math.floor(w/(2**j))%2)part+=2**Math.floor(j/2);
  return part;
}
function parityFibre(p, fixed, target, options={}) {
  const graph=parityGraph(fixed,p), n=graph.length, pairs=maximumPairs(graph);
  // Put the lower original site first. This order is also the order in a physical progression.
  for(const a of pairs)a.sort((u,v)=>u-v);
  const edgeCodes=rowCodes(fixed,p), groups=pairs.map(g=>g.slice());
  const matching=pairs.map(([a,b])=>edgeCodes.get((1<<a)|(1<<b)));
  const paired=new Set(pairs.flat());
  for(let j=0;j<n;j++)if(!paired.has(j))groups.push([j]);
  const m=pairs.length, g=groups.length, slack=g-target;
  if(slack<0)return {p,fixed,target,matching,blockers:[],cases:0,expected:[],survivors:[]};
  const columns=transpose(m),domain=(1n<<BigInt(2**m))-1n;
  const group=Array(n), fullColumns=Array(n);
  for(let i=0;i<g;i++)for(let e=0;e<groups[i].length;e++){
    const j=groups[i][e];group[j]=i;
    fullColumns[j]=i>=m?domain:e===1?columns[i]:domain^columns[i];
  }
  const candidates=[];
  for(const [mask,code] of edgeCodes){
    let intersect=domain, active=0;
    for(let bits=mask;bits;bits&=bits-1){
      const j=31-Math.clz32(bits&-bits);
      intersect &= fullColumns[j];active |= 1<<group[j];
    }
    if(intersect)candidates.push({code,active,intersect,size:population(mask)});
  }
  candidates.sort((a,b)=>a.size-b.size||a.code-b.code);
  const empties=exactOmissions(g,slack),used=new Set(),survivors=[];
  const byCode=new Map(candidates.map(r=>[r.code,r]));
  const expected=[31804531573431,32608170874599].filter(w=>physicalMask(w,p)===fixed);
  const program=options.blockers?options.blockers.map(c=>byCode.get(c)):candidates;
  if(program.some(x=>!x))throw Error('invalid row in program');
  for(const empty of empties){
    let remaining=domain;
    for(let j=0;j<m;j++)if(empty&(1<<j))remaining &= ~columns[j];
    for(const {active,intersect,code} of program) {
      if(active&empty)continue;
      const next=remaining&~intersect;
      if(next!==remaining)used.add(code);
      remaining=next;
      if(!remaining)break;
    }
    while(remaining){
      const bit=remaining&-remaining;
      const choice=bit.toString(2).length-1;
      let whole=0;
      for(let j=0;j<45;j++){
        const i=Math.floor(j/2);
        if(j%2===p?(fixed&(1<<i)):(!(empty&(1<<group[i]))&&((fullColumns[i]>>BigInt(choice))&1n)))whole+=2**j;
      }
      survivors.push(whole);
      remaining^=bit;
    }
  }
  survivors.sort((a,b)=>a-b);
  if(survivors.length!==expected.length||survivors.some((w,i)=>w!==expected[i]))throw Error('unexpected extremal fibre '+[p,fixed,survivors,expected]);
  return {p,fixed,target,matching,blockers:[...used],cases:empties.length,expected,survivors};
}
function replayByWords(record) {
  const {p,fixed,target,matching,blockers} = record;
  const width=22+p, groups=[], used=new Set();
  function decode(code) {
    const a=Math.floor(code/16),d=code%16;
    if (!d || a+3*d>=45) throw Error('invalid physical row');
    const moving=[];
    for(let i=0;i<4;i++){
      const x=a+i*d,j=Math.floor(x/2);
      if(x%2===p) {if(!(fixed & (1<<j)))throw Error('missing fixed site');}
      else moving.push(j);
    }
    return moving;
  }
  for(const code of matching) {
    const pair=decode(code);
    if(pair.length!==2 || pair.some(j=>used.has(j)))throw Error('invalid matching');
    for(const j of pair)used.add(j);
    groups.push(pair);
  }
  for(let j=0;j<width;j++)if(!used.has(j))groups.push([j]);
  const clauses=blockers.map(code=>decode(code).reduce((mask,j)=>mask|(1<<j),0));
  const out=[];
  let visits=0;
  for(const empty of exactOmissions(groups.length,groups.length-target)){
    let base=0, forks=[];
    for(let i=0;i<groups.length;i++) {
      if(empty&(1<<i))continue;
      const group=groups[i];
      base|=1<<group[0];
      if(group.length===2)forks.push((1<<group[0])|(1<<group[1]));
    }
    const words=new Int32Array(1<<forks.length);
    words[0]=base;
    for(let i=0;i<forks.length;i++){
      const prefix=1<<i;
      for(let j=0;j<prefix;j++)words[prefix+j]=words[j]^forks[i];
    }
    for(const other of words){
      visits++;
      if(clauses.some(mask=>(other&mask)===mask))continue;
      let word=0;
      for(let x=0;x<45;x++)if((x%2===p?fixed:other)&(1<<Math.floor(x/2)))word+=2**x;
      const b=BigInt(word);
      for (let d=1n;3n*d<45n;d++)if(b&(b>>d)&(b>>(2n*d))&(b>>(3n*d)))throw Error('a recorded physical row was missed: '+word);
      out.push(word);
    }
  }
  return {visits,words:out.sort((a,b)=>a-b)};
}

function pack(codes) {
  return codes.reduceRight((v,code) => (v << 10n) + BigInt(code), 0n).toString(16);
}

const cases = [[0,13,11], [0,14,10], [1,13,11], [1,12,12]];
const records = [], survivors = new Set();
let occupations = 0, boards = 0;
for (const [parity, fixedSize, target] of cases) {
  const width = 23 - parity;
  const words = validMasks(width, fixedSize).filter(w => w <= reversedWord(w,width)).sort((a,b) => a-b);
  for (const word of words) {
    const record = parityFibre(parity, word, target);
    const replay = replayByWords(record);
    assert.deepEqual(replay.words, record.survivors);
    occupations += record.cases;
    boards += replay.visits;
    for (const physical of replay.words) {
      survivors.add(physical);
      let reflected = 0;
      for (let i=0; i<45; i++) reflected = 2*reflected + (Math.floor(physical/2**i)%2);
      survivors.add(reflected);
    }
    records.push([parity,target,word,pack(record.matching),pack(record.blockers)].join('\t'));
  }
}
assert.deepEqual([...survivors].sort((a,b)=>a-b),[31804531573431,32608170874599]);
assert.deepEqual([records.length,occupations,boards],[2838,6687,8329728]);
const path = new URL('parity45-exact24.tsv', import.meta.url);
const source = records.join('\n')+'\n';
if(process.argv.includes('--write')) writeFileSync(path,source);
else assert.equal(readFileSync(path,'utf8'),source);
console.log(JSON.stringify({profiles:records.length,occupations,concrete_boards:boards,survivors:[...survivors]}));
