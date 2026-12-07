import {readFileSync} from 'node:fs';
import {dirname,join} from 'node:path';
import {fileURLToPath} from 'node:url';

function verify(modelsText, diagrams, fitsFiles, additionalGrams) {
  const models = new Map(modelsText.trim().split('\n').map(line => {
    const [id, kind, n, colours] = line.trim().split(/\s+/);
    return [Number(id), {kind, n:Number(n), colours:Array.from(colours,Number)}];
  }));
  const insist = (v, s) => { if (!v) throw Error(s); };
  const pairs = n => n*(n-1)/2;
  const pack = (values,bits) => values.reduceRight((word,v)=>(word<<BigInt(bits))+BigInt(v),0n);
  const unpack = (w,n,bits) => Array.from({length:n},(_,i)=>Number(w>>BigInt(bits*i)&((1n<<BigInt(bits))-1n)));
  for (const m of additionalGrams.matchAll(/def raw(600[01]) : Certificate := \{word:=(\d+),/g)) {
    models.set(+m[1],{kind:'additional',n:5,colours:unpack(BigInt(m[2]),10,3)});
  }
  const edge = (n,word,i,j) => {
    const a=Math.min(i,j),b=Math.max(i,j);
    insist(a>=0 && b<n && a<b,'pair outside diagram');
    return word[a*(2*n-a-1)/2+b-a-1];
  };
  const diagramEdge = (root,outer,links,i,j) => {
    const a=Math.min(i,j),b=Math.max(i,j);
    if (b<root.n) return edge(root.n,root.colours,a,b);
    if (a<root.n) return +outer[b-root.n][a];
    return edge(outer.length,links,a-root.n,b-root.n);
  };
  const tuples=new Map();
  for(const [root,source] of fitsFiles) {
    const diags=new Map([...source.matchAll(/^def d(\d+) : Diagram := ⟨(\d+),(\d+),\[([\d, ]*)\],(\d+)⟩$/gm)]
      .map(m=>[m[1],[BigInt(m[2]),BigInt(m[3]),m[4].trim()?m[4].split(',').map(BigInt):[],BigInt(m[5])]]));
    for(const m of source.matchAll(/^def s(\d+) : Leaf := ⟨(\d+),(\d+),(\d+),(\d+),(\d+)⟩$/gm)) {
      insist(diags.has(m[1]),'unmatched leaf');
      tuples.set(+m[1],{root,diagram:diags.get(m[1]),leaf:m.slice(2).map(BigInt)});
    }
  }
  const same=(a,b)=>String(a)===String(b);
  const tags={}, mainTargets=new Set(), forbidden=new Set(), roots=new Set();
  let labels=0;
  for (const [idx,r] of diagrams.leaves.entries()) {
    const root=models.get(r.root),w=r.witness,model=models.get(w.id),t=tuples.get(idx);
    insist(t && t.root===r.root && root.kind==='K','incorrect order or root '+idx);
    insist(model.n===w.sites.length && model.colours.length===pairs(model.n),'incorrect leaf arity');
    insist(w.sites.every(i=>Number.isInteger(i)&&i>=0&&i<root.n+r.stars.length) &&
      new Set(w.sites).size===w.sites.length && new Set(w.colours).size===w.colours.length &&
      w.colours.every(i=>Number.isInteger(i)&&0<=i&&i<5),'not an embedding');
    insist(r.link.length===pairs(r.stars.length) && r.stars.every(s=>s.length===root.n&&/^[0-4]+$/.test(s)),'invalid diagram');
    if(w.tag==='main') {
      insist(model.kind==='K'&&root.n===model.n&&!w.colours.includes(4),'replacement is not an equally large diameter-free core');
      mainTargets.add(w.id);
    } else {
      insist((w.tag==='F'&&model.kind==='F')||(w.tag==='additional'&&model.kind==='additional'),'non-obstruction leaf');
      forbidden.add(w.id);
    }
    const d=[BigInt(root.n),pack(root.colours,3),r.stars.map(s=>pack(Array.from(s,Number),3)),pack(r.link,3)];
    const s=[BigInt(model.n),BigInt(1+Math.max(...model.colours)),pack(model.colours,3),pack(w.sites,4),pack(w.colours,3)];
    insist(d.every((v,i)=>same(v,t.diagram[i])) && s.every((v,i)=>same(v,t.leaf[i])),'mismatch with actual generated Lean declarations '+idx);
    for(let i=0;i<model.n;i++) for(let j=i+1;j<model.n;j++) {
      const actual=diagramEdge(root,r.stars,r.link,w.sites[i],w.sites[j]);
      insist(actual===w.colours[edge(model.n,model.colours,i,j)],'wrong measured label '+idx);
      labels++;
    }
    roots.add(r.root);
    tags[w.tag]=(tags[w.tag]||0)+1;
  }
  const profiles={};
  for(const t of diagrams.triple) {
    const root=models.get(t.root),n=root.n+t.stars.length,counts=[0,0,0,0,0];
    insist(n===9 && t.links.length===3,'invalid triple size');
    for(let i=0;i<n;i++) for(let j=i+1;j<n;j++) counts[diagramEdge(root,t.stars,t.links,i,j)]++;
    insist(same(counts,t.hist),'triple hist differs from measured colours');
    const diameterMinimum=counts[4]+11-n;
    const minimum=counts.slice(0,4).reduce((s,v)=>s+Math.max(12,v),diameterMinimum);
    insist(minimum>55,'surviving capacity bound '+t.root);
    const key=counts.join(',');
    (profiles[key]??={copies:0,nine_site_diameter:counts[4],eleven_site_diameter_minimum:diameterMinimum,
      required_unordered_pairs:minimum,available:55}).copies++;
  }
  insist(models.size===5527 && roots.size===13 && tuples.size===448 && diagrams.leaves.length===448 &&
         diagrams.triple.length===10 && Object.keys(profiles).length===4,'coverage count');
  return {catalogue_models:models.size-2,additional_gram_models:2,roots:roots.size,concrete_lean_leaves:tuples.size,
    measured_witness_edges:labels,tags,distinct_direct_obstructions:forbidden.size,
    replacement_ids:[...mainTargets].sort((a,b)=>a-b),triple_profiles:profiles};
}

const base=dirname(fileURLToPath(import.meta.url));
const read=path=>readFileSync(join(base,path),'utf8');
const data=JSON.parse(read('exceptional-leaves-without-circle-assumptions.json'));
const ids=[...new Set(data.leaves.map(leaf=>leaf.root))];
const fits=ids.map(id=>[id,read('exceptional-lean/ExceptionalFits'+id+'.lean')]);
const output=verify(read('../models.tsv'),data,fits,read('exceptional-lean/ExceptionalGramCircle.lean'));
process.stdout.write(JSON.stringify(output,null,2)+'\n');
