import assert from "node:assert/strict";
import {readFileSync} from "node:fs";

const reference = 1146619972325708279813037147n;
const full = (1n << 90n)-1n;
function bits(word) {
  const result = [];
  while (word) {
    const bit = word & -word;
    result.push(bit);
    word ^= bit;
  }
  return result;
}
const distances = Array.from({length:29}, (_,i) => BigInt(i+1));
function allowed(word) {
  return distances.every(d => !(word & (word>>d) & (word>>(2n*d)) & (word>>(3n*d))));
}
function extensionsBlocked(word) {
  let blocked = 0n;
  for (const d of distances) {
    const p = word>>d, q = word>>(2n*d), r = word>>(3n*d);
    const a = word<<d, b = word<<(2n*d), c = word<<(3n*d);
    blocked |= (p&q&r) | (a&p&q) | (b&a&p) | (c&b&a);
  }
  return blocked;
}
function nearReference() {
  const baseSites = bits(reference), outside = full ^ reference;
  const maximumWords = new Set(), tiers = [];
  function visit(removed, start, loss) {
    const kept = reference ^ removed;
    const available = outside & ~extensionsBlocked(kept);
    let subset = available;
    const tier = tiers[loss] ??= {loss,profiles:0, free_boards:0, size_40:0};
    tier.profiles++;
    while (true) {
      const board = kept | subset;
      if (allowed(board)) {
        tier.free_boards++;
        const population = 40-loss+bits(subset).length;
        if (population > 40) throw Error("Unexpected larger board "+board);
        if (population === 40) {
          tier.size_40++;
          maximumWords.add(board);
        }
      }
      if (!subset) break;
      subset = (subset-1n)&available;
    }
    if (loss<5) {
      for (let i=start;i<baseSites.length;i++) visit(removed|baseSites[i],i+1,loss+1);
    }
  }
  visit(0n,0,0);
  return {maximumWords,tiers};
}
function reflectsAndTranslations(words) {
  const result = new Set();
  for (const word of words) {
    let reflected = 0n;
    for (let j=0n;j<90n;j++) if (word & (1n<<j)) reflected |= 1n<<(89n-j);
    for (let seed of [word,reflected]) {
      while (!(seed&1n)) seed >>= 1n;
      while (seed<=full) {result.add(seed);seed <<= 1n;}
    }
  }
  return result;
}
function exchangeClosure(initial, maxDistance) {
  const number = new Map(bits(full).map((b,i)=>[b,i]));
  const incidence = Array.from({length:90},()=>[]);
  const pairIncidence = Array.from({length:90},()=>Array.from({length:90},()=>[]));
  for (let d=1;3*d<90;d++) for (let start=0;start+3*d<90;start++) {
    const row=[0,1,2,3].map(i=>start+i*d);
    const mask=row.reduce((w,x)=>w|(1n<<BigInt(x)),0n);
    for (const x of row) {
      const rest=mask^(1n<<BigInt(x));
      incidence[x].push(rest);
      for (const y of row) if(x<y) pairIncidence[x][y].push(rest^(1n<<BigInt(y)));
    }
  }
  const queue=[...initial], words=new Set(initial), counts=[0,0,0];
  for (let i=0;i<queue.length;i++) {
    const board=queue[i], outside=bits(full^board), incident=new Map();
    function add(next,d) {
      if (next>board) counts[d]++;
      if (!words.has(next)) { words.add(next);queue.push(next); }
    }
    for (const x of outside) {
      const rows=incidence[number.get(x)].filter(row=>(board&row)===row);
      if (!rows.length) throw Error("Found a 41-site extension");
      incident.set(x,rows);
      let common=board;
      for (const row of rows) common &= row;
      for (const p of bits(common)) add((board^p)|x,1);
    }
    if (maxDistance===1) continue;
    for (let a=0;a<outside.length;a++) for (let b=a+1;b<outside.length;b++) {
      const x=outside[a],y=outside[b];
      const extra=pairIncidence[number.get(x)][number.get(y)].filter(row=>(row&board)===row);
      const constraints=[...incident.get(x),...incident.get(y),...extra];
      const neighbors=new Set();
      for (const p of bits(constraints[0])) {
        let possible=board^p;
        for (const row of constraints) if (!(row&p)) possible &= row;
        for (const q of bits(possible)) neighbors.add((board^p^q)|x|y);
      }
      for (const next of neighbors) add(next,2);
    }
  }
  return {words,edges:counts.slice(1)};
}
function enumerateWitnesses() {
  const {maximumWords,tiers}=nearReference();
  const translated=reflectsAndTranslations(maximumWords);
  const first=exchangeClosure(translated,1), second=exchangeClosure(first.words,2);
  const ordered=[...second.words].sort((a,b)=>a<b ? -1 : a>b ? 1 : 0);
  const leftHistogram={},spanHistogram={};
  for (const w of ordered) {
    if (!allowed(w)||w>full||bits(w).length!==40) throw Error("Invalid witness "+w);
    const left=bits(w&((1n<<45n)-1n)).length;
    const span=w.toString(2).length-(w&-w).toString(2).length+1;
    leftHistogram[left]=(leftHistogram[left]??0)+1;
    spanHistogram[span]=(spanHistogram[span]??0)+1;
  }
  return {reference:String(reference),tiers,translated:translated.size,
    one_exchange:{count:first.words.size,edges:first.edges[0]},
    two_exchange:{count:ordered.length,edges_distance_one:second.edges[0],edges_distance_two:second.edges[1]},
    left_population:leftHistogram,span:spanHistogram,words:ordered.map(String)};
}

const actual = enumerateWitnesses();
const saved = JSON.parse(readFileSync(new URL("./witnesses.json",import.meta.url),"utf8"));
assert.deepEqual(actual,saved);
console.log(JSON.stringify({...actual,words:actual.words.length}));
