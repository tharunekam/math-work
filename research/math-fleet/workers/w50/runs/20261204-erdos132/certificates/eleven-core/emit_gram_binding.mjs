import fs from 'node:fs';
import path from 'node:path';
import {fileURLToPath} from 'node:url';

const root = path.dirname(fileURLToPath(import.meta.url));
const read = p => fs.readFileSync(path.join(root, p), 'utf8');
const fields = JSON.parse(read('exact-projective-fields.json')).filter(r => r.k === 4);
const charts = JSON.parse(read('four-coefficient-spokes.json'));
const systems = {};
for (const file of fs.readdirSync(path.join(root, 'field-equations')).filter(f => f.endsWith('.lean'))) {
  for (const block of read('field-equations/' + file).split('namespace Erdos132.ElevenSpectrum.Root').slice(1)) {
    const id = Number(block.match(/^\d+/)[0]), chunk = block.split('end Erdos132.ElevenSpectrum')[0];
    const parse = s => JSON.parse(s.replaceAll('(', '[').replaceAll(')', ']'));
    const table = {};
    for (const m of chunk.matchAll(/^def (spectrum|coordinates\d+) : System := ⟨(\d+),(0x[0-9a-f]+),[^\n]+\n([\s\S]+?)\]⟩$/gm)) {
      const targets = Array.from(m[4].matchAll(/⟨(\[[^\]]*\]),-?\d+,/g), row => parse(row[1]));
      table[m[1]] = {k: Number(m[2]), word: BigInt(m[3]).toString(), targets};
    }
    const seeds = Array.from(chunk.matchAll(/^def seed\d+ : Poly := (.*)$/gm), m => parse(m[1]));
    systems[id] = {page: file.slice(0,-5), systems: table, seeds};
  }
}
const ss = n => String(n).padStart(2, '0');
const ordering = new Map(charts.map((c, i) => [c.id + '_' + c.index, Math.floor(i/8)]));
const pages = new Map();
const tally = {rootTypes: 0, irreducibleBranches: 0, singleFactorRoots: 0, doubleFactorRoots: 0, productIdentities: 0,
  seedIdentities: 0, measuredCoordinateIdentities: 0, firstCoordinateZeroIdentities: 0, mixedGramCoordinateRows: 0};
const zero = () => new Map(), one = () => new Map([[1,1n]]), atom = k => new Map([[[2,3,5,7][k],1n]]);
function add(a, b, c=1n) {
  const r = new Map(a);
  for (const [k, v] of b) {
    const z = (r.get(k) || 0n) + v*c;
    if (z) r.set(k,z); else r.delete(k);
  }
  return r;
}
function mul(a, b) {
  let r = zero();
  for (const [i,x] of a) for (const [j,y] of b) r = add(r,new Map([[i*j,x*y]]));
  return r;
}
function pow(a, k) {let r=one(); for (let i=0;i<k;i++) r=mul(r,a); return r;}
function hom(z, base, N, cs) {
  return cs.reduce((r,c,i) => add(r,mul(pow(z,i),pow(base,N-i)),BigInt(c)),zero());
}
function same(poly, pairs, label) {
  const rhs = new Map(pairs.map(([i,c]) => [i,BigInt(c)]));
  if (add(poly,rhs,-1n).size) throw Error(label);
}
function page(n) {
  if (!pages.has(n)) pages.set(n,{imports:new Set(['FieldGramBinding','FieldPrimitivePage'+ss(n)]), rows:[]});
  return pages.get(n);
}
for (const row of fields) {
  const {id,fields: factors,primitive_linear_form: weights} = row, sys = systems[id];
  const Z = weights.reduce((t,c,i) => add(t,atom(i),BigInt(c)),zero()), Q=atom(0);
  const branchNames = factors.map((_,i) => 'PrimitiveData.p'+id+'_'+i);
  const seeds = factors.map(f => hom(Z,Q,f.defining_factor.length-1,f.defining_factor));
  const spectrum = sys.systems.spectrum;
  if (spectrum.targets.length!==1 || spectrum.k!==4 || seeds.length!==sys.seeds.length || ![1,2].includes(seeds.length)) throw Error('spectrum '+id);
  same(seeds.reduce(mul,one()),spectrum.targets[0],'product '+id);
  tally.rootTypes++; tally.productIdentities++; tally[seeds.length===1?'singleFactorRoots':'doubleFactorRoots']++;
  const firstPage = page(ordering.get(id+'_0')), baseNS = 'Erdos132.ElevenSpectrum.Root'+id+'.';
  for (let i=0;i<seeds.length;i++) firstPage.imports.add('FieldPrimitivePage'+ss(ordering.get(id+'_'+i)));
  firstPage.imports.add(sys.page);
  firstPage.rows.push('theorem spectrum_'+id+' : spectrumOK '+baseNS+'spectrum '+JSON.stringify(weights)+' ['+branchNames.join(',')+']=true := by decide +kernel\n#print axioms spectrum_'+id);
  for (const [i,f] of factors.entries()) {
    const key=id+'_'+i, m=charts.find(c=>c.id===id&&c.index===i), sysC=sys.systems['coordinates'+i];
    const word=[...m.word].reduce((k,d,j)=>k+(BigInt(d)<<BigInt(3*j)),0n).toString();
    if (sysC.word!==word || spectrum.word!==word || sysC.k!==4 || sysC.targets.length!==3) throw Error('word '+key);
    same(seeds[i],sys.seeds[i],'seed '+key); tally.seedIdentities++;
    const L=BigInt(f.defining_factor.at(-1)), h=BigInt(f.ratios[0][0]), N=Math.max(0,f.defining_factor.length-3), LZ=add(zero(),Z,L);
    for (let k=0;k<4;k++) {
      if (f.ratios[k].length>N+2) throw Error('degree '+key);
      const term=add(hom(LZ,Q,N+1,f.ratios[k]),mul(atom(k),pow(Q,N)),-h);
      same(term,k?sysC.targets[k-1]:[],'coordinate '+key+' '+k);
      tally.measuredCoordinateIdentities++;
      tally[k?'mixedGramCoordinateRows':'firstCoordinateZeroIdentities']++;
    }
    const sec=page(ordering.get(key)); sec.imports.add(sys.page); tally.irreducibleBranches++;
    sec.rows.push('theorem coordinates_'+key+' : coordinatesOK '+baseNS+'coordinates'+i+' '+baseNS+'seed'+i+' '+JSON.stringify(weights)+' PrimitiveData.p'+key+' Data.r'+key+' Erdos132.FieldSpoke.Data.r'+key+'=true := by decide +kernel\n#print axioms coordinates_'+key);
  }
}
if (tally.rootTypes!==152 || tally.irreducibleBranches!==159 || tally.measuredCoordinateIdentities!==636) throw Error('incomplete scan');
const out=path.join(root,'gram-binding');
fs.mkdirSync(out,{recursive:true});
for (const [n,{imports,rows}] of pages) fs.writeFileSync(path.join(out,'FieldGramPage'+ss(n)+'.lean'),
  [...imports].sort().map(i=>'import '+i).join('\n')+'\n\nnamespace Erdos132.FieldReparam.Gram\nset_option maxRecDepth 100000\nset_option maxHeartbeats 10000000\n\n'+rows.join('\n\n')+'\n\nend Erdos132.FieldReparam.Gram\n');
fs.writeFileSync(path.join(out,'polynomial-audit.json'),JSON.stringify(tally,null,2)+'\n');
