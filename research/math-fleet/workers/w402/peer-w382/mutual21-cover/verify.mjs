import { readFileSync } from 'node:fs';
import { createHash } from 'node:crypto';

function verifyCover(raw, proof) {
  function check(test, message) { if (!test) throw Error(message); }
  function popcount(n) { let k = 0; for (; n; n &= n - 1n) k++; return k; }
  const rows = raw.trim().split(/\r?\n/).map(line => {
    const [left, right] = line.trim().split(/\s+/).map(BigInt);
    check(left >= 0n && right >= 0n && left < 2n**45n && right < 2n**45n, 'width');
    check(popcount(left) === 21 && popcount(right) === 21, 'population');
    return [left,right];
  });
  check(rows.length === 4433, 'domain size');
  const aps = [];
  for (let d=1; 3*d<90; d++) for (let a=0; a+3*d<90; a++) {
    if (a+d < 45 && 45 <= a+2*d) aps.push([a,d]);
  }
  check(aps.length === 337, 'column count');
  const masks = aps.map(([a,d]) => [(1n<<BigInt(a)) | (1n<<BigInt(a+d)),(1n<<BigInt(89-a-2*d)) | (1n<<BigInt(89-a-3*d))]);
  const inc = rows.map(([left,right]) => masks.map(([l,r],c) => (left&l)===l && (right&r)===r ? c : -1).filter(c => c>=0));
  check(inc.reduce((n,r)=>n+r.length,0) === 60835, 'physical incidences');
  const seen = new Set(), leafChecks = [];
  function visit(path) {
    const name = path.map(([c,v]) => `${c}:${v}`).join(',');
    check(!seen.has(name) && Object.hasOwn(proof.tree,name), 'missing or repeated node');
    seen.add(name);
    const node=proof.tree[name], fixed=new Map(path);
    if (Object.hasOwn(node,'split')) {
      const c=node.split;
      check(Number.isInteger(c) && c>=0 && c<aps.length && !fixed.has(c), 'illegal split');
      visit([...path,[c,0]]);
      visit([...path,[c,1]]);
      return;
    }
    const cap=aps.map(()=>0n), used=new Set(); let rhs=0n;
    for (const [r,v] of node.weight) {
      check(Number.isInteger(r) && r>=0 && r<rows.length && !used.has(r), 'row index');
      check(Number.isSafeInteger(v) && v>0, 'positive integral weight');
      used.add(r); const w=BigInt(v); rhs+=w;
      for (const c of inc[r]) cap[c]+=w;
    }
    let fixedOn=0, max=0n;
    for (let c=0;c<cap.length;c++) {
      if (fixed.get(c)===1) { fixedOn++; rhs-=cap[c]; }
      else if (!fixed.has(c) && cap[c]>max) max=cap[c];
    }
    check(rhs===BigInt(node.reward) && fixedOn===node.fixed && max===BigInt(node.capacity), 'recorded subtotal');
    const excess=rhs-BigInt(proof.target-1-fixedOn)*max;
    check(excess>0n, 'insufficient lower bound');
    leafChecks.push({path:name, weighted_rows:used.size, rhs:String(rhs), max:String(max), fixed:fixedOn, excess:String(excess)});
  }
  visit([]);
  check(seen.size===Object.keys(proof.tree).length,'unreachable node');
  return {minimum_cover_lower_bound:proof.target, physical_rows:rows.length, crossing_progressions:aps.length, incidences:60835, nodes:seen.size, leaves:leafChecks};
}

const raw = readFileSync(process.argv[2]);
const proof = JSON.parse(readFileSync(process.argv[3] || new URL('./lower27.json',import.meta.url),'utf8'));
if (createHash('sha256').update(raw).digest('hex') !== proof.domain_sha256) throw Error('unexpected physical input');
console.log(JSON.stringify(verifyCover(raw.toString('utf8'),proof),null,2));
