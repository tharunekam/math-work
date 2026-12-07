import { readFileSync } from 'node:fs';
import { createHash } from 'node:crypto';
import { gunzipSync } from 'node:zlib';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import { physicalAdj, exactPhysical, vHull } from './verify-pole-physical-skeleton.mjs';
import { rankMod, poleOrderList } from './verify-pole-extreme-fibers.mjs';
import { adaptiveCatalog, physicalTable } from './verify-pole-296-pyramids.mjs';

const file = name => new URL(name, import.meta.url);
const read = name => JSON.parse(readFileSync(file(name)));
function requireTruth(condition, message) { if (!condition) throw Error(message); }
const previous = 'pole-298-inner-faces.json';
const original = JSON.parse(execFileSync(process.execPath,
  ['--max-old-space-size=230', '--max-semi-space-size=4', fileURLToPath(file('verify-pole-298-inner-faces.mjs'))],
  { encoding: 'utf8' }));
const absent = new Set(original.omitted);
requireTruth(original.retained === 1265 && absent.size === 6, 'original parent');
const digest = createHash('sha256').update(readFileSync(file(previous))).digest('hex');
const reduced = read('pole-physical-skeleton-input.json').find(x => x.u === 63);
const rows = exactPhysical(63, reduced), V = vHull(rows).V, adj = physicalAdj();
const units = Array.from({ length: 16 }, (_, j) => Array.from({ length: 16 }, (_, i) => +(i === j)));
const forms = units.concat(rows);
const add = x => x.reduce((a,b) => a+b,0);
const dot = (v,w) => v.reduce((s,x,i) => s+x*w[i], 0);
const prices = z => adj.map(mask => z.reduce((s,x,k) => s+((mask>>k)&1)*x, 0));
const contained = (a,b) => a.every(x=>b.includes(x));
function gcd(a,b){while(b!==0n)[a,b]=[b,a%b];return a;}
function reducedPair(n,d){const g=gcd(n,d);return [n/g,d/g];}
function pairString([n,d]){return [String(n),String(d)];}
const oldLaw=read('pole-298-facet-8-copositive.json');
requireTruth(oldLaw.negative_components.every(c=>!c.ids.includes(541)),'entire original apex row lies outside negative components');
requireTruth(V[541][8]===3,'exposed apex coordinate');
const order=poleOrderList(adj),tables=physicalTable(V[541],adj,order,adaptiveCatalog(adj,order)).bytes;
let baseNumerator=0n,baseDenominator=0n;
for(const [k,m] of oldLaw.mixture){
  const z=Array.from(tables.subarray(16*k,16*k+16)),D=4*add(V[541])**2-25*dot(z,prices(z));
  requireTruth(Number.isSafeInteger(D),'original apex numerator');baseNumerator+=BigInt(m)*BigInt(D);baseDenominator+=BigInt(m);
}
const baseMargin=reducedPair(baseNumerator,baseDenominator);
requireTruth(baseMargin[0]===1600n&&baseMargin[1]===3n,'original apex margin');
const regionMargins=new Map();
const provenRegions = new Map();
function verify(packet) {
  const {inner_facet: inner, root_apices: apices} = packet;
  requireTruth(packet.region===298 && packet.outer_facet===8 && packet.parent_certificate_sha256===digest, 'source binding');
  requireTruth(apices.join() === (inner===29?'541':'541,11476'), 'root apices');
  const base=V.flatMap((v,i)=>v[8]===0 && dot(forms[inner],v)===0?[i]:[]);
  requireTruth(apices.every(i=>!base.includes(i)), 'base excludes apex');
  const rank=rankMod(base.concat(apices).map(i=>V[i]));
  requireTruth(rank === (inner===29?15:16),'pyramid dimension');
  const controls = new Map();
  for (const [key, choices] of Object.entries(packet.controls)) {
    const i=Number(key),w=V[i],W=add(w);
    requireTruth(base.includes(i)||apices.includes(i),'supported generator');
    controls.set(i,choices.map(z=>{
      requireTruth(z.length===16&&add(z)===W&&z.every((x,k)=>Number.isSafeInteger(x)&&0<=x&&x<=2*w[k]),'physical half');
      return {z,az:prices(z)};
    }));
  }
  const seen=new Set();
  let cuts=0, known=0, entries=0, policies=0, margin=null;
  const includeMargin = v => { if(margin===null||v[0]*margin[1]<margin[0]*v[1])margin=v; };
  function leaf(ids, key) {
    requireTruth(!seen.has(key)&&Number.isInteger(key)&&0<=key&&key<packet.leaves.length,'leaf reference');
    seen.add(key);
    ids.sort((a,b)=>a-b);
    const distributions=packet.leaves[key].map(([p,sel])=>{
      requireTruth(Number.isSafeInteger(p)&&p>0&&sel.length===ids.length,'selector probability');
      return [BigInt(p),sel.map((k,j)=>{const bank=controls.get(ids[j]);requireTruth(Number.isInteger(k)&&k>=0&&k<bank.length,'selector index');return bank[k];})];
    });
    policies+=distributions.length;
    const den=distributions.reduce((s,[p])=>s+p,0n);requireTruth(den>0n,'positive distribution');
    const masses=ids.map(i=>BigInt(add(V[i])));
    for(let j=0;j<ids.length;j++)for(let k=0;k<=j;k++){
      let e=0n;
      for(const [p,halves] of distributions){const d=dot(halves[j].z,halves[k].az);requireTruth(Number.isSafeInteger(d),'exact physical product');e+=p*BigInt(d);}
      const residual=4n*den*masses[j]*masses[k]-25n*e;
      requireTruth(residual>=0n,'physical quadratic comparison');entries++;
      if(j===k&&ids[j]===541)includeMargin(reducedPair(residual,den));
    }
  }
  function walk(face, roots, tree) {
    if(tree[0]==='k'){
      const available = tree.length === 1 ? (i => !absent.has(i)) : (i => provenRegions.get(tree[1])?.has(i));
      requireTruth(face.concat(roots).every(available),'known generator');
      includeMargin(tree.length===1?baseMargin:regionMargins.get(tree[1]));known++;return;
    }
    if(tree[0]==='p'){leaf(face.concat(roots),tree[1]);return;}
    const [a,children]=tree;requireTruth(face.includes(a),'true pulling vertex');
    const all=new Map();
    for(const row of forms){const v=face.filter(i=>dot(row,V[i])===0);if(v.length<face.length)all.set(v.join(),v);}
    const fs=[...all.values()];const expected=new Set(fs.filter(x=>!x.includes(a)&&!fs.some(y=>x.length<y.length&&contained(x,y))).map(v=>v.join()));
    for(const [j,t]of children){const child=face.filter(i=>dot(forms[j],V[i])===0);requireTruth(expected.delete(child.join()),'true opposing facet');walk(child,roots.concat(a),t);}
    requireTruth(expected.size===0,'complete original facets');cuts++;
  }
  walk(base,apices,packet.tree);
  requireTruth(seen.size===packet.leaves.length,'all supplied local distributions used');
  provenRegions.set(inner,new Set(base.concat(apices)));
  requireTruth(margin!==null,'apex margin recorded');regionMargins.set(inner,margin);
  return {inner_facet:inner,rank,generators:base.length+apices.length,cuts,known,physical_regions:seen.size,policies,original_integer_comparisons:entries,apex_diagonal_margin:pairString(margin),w8_quadratic_gap:pairString(reducedPair(margin[0],1800n*margin[1]))};
}
const args=process.argv.slice(2);
const assemble=args.includes('--assemble');
const files=args.filter(name=>name!=='--assemble');
requireTruth(files.length>0,'supply at least one physical subdivision');
const pending=files.map(name=>JSON.parse(gunzipSync(readFileSync(file(name)))));
function prerequisites(node, out=new Set()) {
  if (node[0] === 'k') { if (node.length === 2) out.add(node[1]); }
  else if (node[0] !== 'p') for (const [, child] of node[1]) prerequisites(child, out);
  return out;
}
const results=[];
while (pending.length) {
  const pos=pending.findIndex(packet=>[...prerequisites(packet.tree)].every(f=>provenRegions.has(f)));
  requireTruth(pos >= 0,'missing or cyclic prerequisite');
  const packet=pending.splice(pos,1)[0];
  requireTruth(!provenRegions.has(packet.inner_facet),'duplicate published facet');
  results.push(verify(packet));
}
if (!assemble) console.log(JSON.stringify(results,null,2));
else {
  const outer=V.flatMap((w,i)=>w[8]===0?[i]:[]);
  const faces=new Map();
  for (const [j,row] of forms.entries()) {
    const ids=outer.filter(i=>dot(row,V[i])===0);
    if (ids.length !== outer.length && !faces.has(ids.join())) faces.set(ids.join(),{j,ids});
  }
  const all=[...faces.values()];
  const opposing=all.filter(x=>!x.ids.includes(11476) &&
    !all.some(y=>x.ids.length<y.ids.length&&contained(x.ids,y.ids)));
  requireTruth(opposing.length===13,'number of genuine inner facets');
  const certified=[],remaining=[];
  for(const {j,ids} of opposing){
    const needed=ids.concat(541,11476);
    const checked=needed.every(v=>!absent.has(v)) || (provenRegions.has(j)&&needed.every(v=>provenRegions.get(j).has(v)));
    (checked?certified:remaining).push(j);
  }
  console.log(JSON.stringify({outer_facet:8,physical_generators:outer.length+1,opposing_facets:opposing.map(f=>f.j),
    certified,remaining,whole_certified:remaining.length===0,subdivisions:results},null,2));
}
