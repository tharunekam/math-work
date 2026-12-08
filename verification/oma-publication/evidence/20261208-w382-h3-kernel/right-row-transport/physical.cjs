// Reconstruct and compare right-board obstruction families from the immutable Lean certificate.
const {readFileSync} = require("node:fs");
const {execFileSync} = require("node:child_process");
const {join} = require("node:path");
const root = join(__dirname, "..");
const full = execFileSync("git", ["cat-file", "blob", "a3134c7cdd70ae970bfc1d369b4e4cfa86fc3b28"], {encoding:"utf8"});
const cores = [...full.matchAll(/checkedHints ⟨(\d+), (\d+), (0x[0-9a-f]+)⟩ \(by decide \+kernel\)/g)]
  .map(match => ({word:Number(match[1]), payload:match[3]}));
const json = p => JSON.parse(readFileSync(join(root,p), "utf8"));
const rank12 = json("rank12-balanced-frontier/partition.json").source_words;
const rank13 = json("rank13-physical-prefixes/partition.json").all_490_words;
const rank14 = json("rank14-right-completion/both/cases.json").oriented_words;
const reverse = n => Number.parseInt(n.toString(2).padStart(45,"0").split("").reverse().join(""),2);
const ordered = words => Array.from(new Set(words)).sort((a,b)=>a-b);
const physical = r => ordered(r.flatMap(w=>[w,reverse(w)]));
const words = ordered([...physical(rank12), ...physical(rank13), ...rank14]);
if (cores.length!==1983 || words.length!==2892) throw Error("The physical inventory changed");

const masks = [], codes = new Map();
function encode(mask) {
  if (!codes.has(mask)) { codes.set(mask,masks.length); masks.push(mask); }
  return codes.get(mask);
}
const progressions = [];
for (let d=1; d<=29; d++) {
  for (let a=0; a+3*d<90; a++) {
    let left=0, right=0;
    for(let j=0; j<4; j++) {
      const x=a+j*d;
      if(x<45) left+=2**x;
      else right+=2**(x-45);
    }
    if(right) progressions.push({lo:left>>>0, hi:Math.floor(left/2**32), row:encode(right)});
  }
}
const originalRows=masks.length, transforms=[];
for(let reflected=0;reflected<2;reflected++) {
  for(let shift=0;shift<45;shift++) {
    const transported=[];
    for(let k=0;k<originalRows;k++) {
      let value=0;
      for(let j=0;j<45;j++) {
        if(Math.floor(masks[k]/2**j)%2) value+=2**(((reflected?44-j:j)+shift)%45);
      }
      transported.push(encode(value));
    }
    transforms.push(transported);
  }
}
const single=Array.from({length:45},(_,i)=>codes.get(2**i));
const big=masks.map(BigInt);
const supersets=big.slice(0,originalRows).map(r=>big.flatMap((s,j)=>(r&s)===r?[j]:[]));
const always=progressions.filter(p=>!p.lo&&!p.hi).map(p=>p.row);
const blocks=Math.ceil(originalRows/32), cache=new Map();
function relations(word) {
  if(cache.has(word)) return cache.get(word);
  const lo=word>>>0, hi=Math.floor(word/2**32);
  const original=new Uint8Array(originalRows), closure=new Uint8Array(masks.length);
  for(const p of progressions) if(((lo&p.lo)>>>0)===p.lo && (hi&p.hi)===p.hi) original[p.row]=1;
  for(let i=0;i<originalRows;i++) if(original[i]) for(const id of supersets[i]) closure[id]=1;
  const vector=new Uint32Array(blocks);
  for(let i=0;i<originalRows;i++) if(closure[i]) vector[i>>>5]|=1<<(i&31);
  let lowSingles=0,highSingles=0;
  for(let j=0;j<45;j++) {
    if(closure[single[j]]) {
      if(j<32)lowSingles|=1<<j;
      else highSingles|=1<<(j-32);
    }
  }
  const result={closure,vector,lowSingles,highSingles};
  cache.set(word,result);
  return result;
}
const coreRelations=cores.map(c=>relations(c.word));
function choices(word) {
  const target=relations(word).closure, hits=new Map();
  for(let t=0;t<transforms.length;t++) {
    const transformed=transforms[t];
    if(always.some(i=>!target[transformed[i]])) continue;
    const permitted=new Uint32Array(blocks);
    for(let i=0;i<originalRows;i++) if(target[transformed[i]]) permitted[i>>>5]|=1<<(i&31);
    let lo=0,hi=0;
    for(let j=0;j<45;j++) {
      if(target[single[((t>=45?44-j:j)+t%45)%45]]) {
        if(j<32)lo|=1<<j;
        else hi|=1<<(j-32);
      }
    }
    for(let c=0;c<coreRelations.length;c++) {
      const core=coreRelations[c];
      if(hits.has(c)||(core.lowSingles&~lo)||(core.highSingles&~hi))continue;
      let ok=true;
      for(let block=0;block<blocks;block++) {
        if(core.vector[block]&~permitted[block]) {ok=false;break;}
      }
      if(ok)hits.set(c,t);
    }
  }
  return hits;
}
const covered=new Map(words.map(w=>[w,choices(w)]));
const report=json("right-row-transport/covers.json");
for(const [label,group] of [["all",words],["rank_13",physical(rank13)]]) {
  const fixed=new Set(group.map(w=>covered.get(w)).filter(m=>m.size===1).flatMap(m=>[...m.keys()]));
  const additions=report[label].extra_core_indices;
  const selected=new Set([...fixed,...additions]);
  if(fixed.size!==report[label].mandatory||selected.size!==report[label].witnesses)throw Error("Wrong cover size");
  const residual=group.filter(w=>![...covered.get(w).keys()].some(c=>fixed.has(c)));
  for(const w of group)if(![...covered.get(w).keys()].some(c=>selected.has(c)))throw Error("Uncovered word "+w);
  // The listed residual boards have pairwise disjoint candidate sets, proving a matching lower bound.
  const disjoint=new Set();
  for(const w of report[label].disjoint_lower_bound_words) {
    if(!residual.includes(w))throw Error("Lower-bound board already covered");
    for(const c of covered.get(w).keys()) {
      if(disjoint.has(c))throw Error("Repeated lower-bound candidate");
      disjoint.add(c);
    }
  }
  if(report[label].disjoint_lower_bound_words.length!==additions.length)throw Error("Incomplete lower bound");
  console.log(label,JSON.stringify({words:group.length, originally_forced:fixed.size, additional:additions.length,
    optimal:selected.size, oriented_incidence:group.reduce((sum,w)=>sum+covered.get(w).size,0)}));
}

// Three sites in [0,44] force a singleton only at right coordinates 0 through 21:
// if a+2d <= 44 then d <= 22 and a+3d <= 66.  Thus every transported
// singleton of a legitimate target must fit in some cyclic interval of 22 sites.
const expectedSpans = [[1,14],[2,27],[4,30],[7,29],[8,33],[11,25],[13,32],[14,30],[16,32],[17,34],[19,32],[22,25]];
for (const [unit,minimum] of expectedSpans) {
  let best = 46;
  for (const core of cores) {
    const source = relations(core.word).closure;
    const moved = [];
    for (let j=0;j<45;j++) if (source[single[j]]) {
      if(j>21)throw Error("Singleton outside the physical forcing interval");
      moved.push(unit*j%45);
    }
    moved.sort((a,b)=>a-b);
    let largestGap=0;
    for(let i=0;i<moved.length;i++) {
      const next=moved[(i+1)%moved.length];
      largestGap=Math.max(largestGap,(next+45-moved[i])%45);
    }
    best=Math.min(best,46-largestGap);
  }
  if(best!==minimum)throw Error("Unexpected affine singleton width for unit "+unit);
}
console.log("AFFINE_EXHAUSTION",JSON.stringify({units_up_to_sign:12,affine_permutations:1080,
  surviving_slopes:[1,44],remaining_maps:90,other_slope_minimal_widths:expectedSpans.slice(1)}));
