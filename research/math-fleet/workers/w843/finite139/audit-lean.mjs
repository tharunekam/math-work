/** Independently reconstruct the exact Lean sources for each weighted class and its proof tree. */
import {createHash} from "node:crypto";
import {execFileSync} from "node:child_process";
import {mkdtempSync, readFileSync, rmSync} from "node:fs";
import {tmpdir} from "node:os";
import {join} from "node:path";
import {fileURLToPath} from "node:url";

function expandKernel139(plan, witness, readPiece, digest, recordSource) {
  const primes = witness.primes, allRows = [], ns = 'Fleet687.Exact139';
  const literal = pairs => '[' + pairs.map(([p,r]) => `(${p},${r})`).join(', ') + ']';
  const label = prefix => 'blocked_' + prefix.map(([p,r]) => `p${p}r${r}`).join('_');
  function emit(stem, imports, declarations, leafCount = 0, branchCount = 0) {
    const source = ['prelude', ...imports.map(name => 'import ' + name), '', 'namespace ' + ns,
      'set_option Elab.async false', 'set_option maxHeartbeats 200000000', 'set_option maxRecDepth 100000',
      '', declarations.join('\n\n'), '', 'end ' + ns, ''].join('\n');
    if (/\b(sorry|admit|axiom|sorryAx|native_decide)\b/.test(source)) throw Error('invalid source term in ' + stem);
    recordSource(stem, source);
    allRows.push({module:stem, bytes:(/[^\x00-\x7f]/.test(source)?unescape(encodeURIComponent(source)).length:source.length), sha256:digest(source), imports, leaves:leafCount, splits:branchCount});
  }
  emit('Spec139', ['WeightedCover'], [
    `def primes : List Nat := [${primes.join(', ')}]`,
    'def spec : Fleet687.Weighted.Spec := ⟨primes, 414, 8⟩',
    'abbrev Profile := Fleet687.Weighted.Profile',
    'abbrev CoversFromPrimes := Fleet687.Weighted.CoversFromPrimes spec',
    'abbrev BlockedFromPrimes := Fleet687.Weighted.BlockedFromPrimes spec',
    'abbrev BucketOK := Fleet687.Weighted.BucketOK spec',
    'abbrev blockedFromPrimes_of_all_residues := @Fleet687.Weighted.blockedFromPrimes_of_all_residues spec',
    'abbrev blockedFromPrimes_of_leaf := @Fleet687.Weighted.blockedFromPrimes_of_leaf spec',
    'abbrev leafOK_of_bucketOK := @Fleet687.Weighted.leafOK_of_bucketOK spec']);
  for (const phase of plan.representatives) {
    const [b,c,r] = phase.split('-'), piece = readPiece(b+c+'-'+r+'.json');
    const prefix = 'Kernel139P' + b + c + r, fixed = [[2,0],[3,+b],[5,+c],[7,+r]];
    const owners = new Map(), forks = [];
    let leaves = [], leafNumber = 0;
    function flushLeaves() {
      if (!leaves.length) return;
      const stem = prefix + 'L' + String(leafNumber++).padStart(4,'0');
      emit(stem,['Spec139'],leaves.map(x=>x.body),leaves.length);
      for (const x of leaves) owners.set(x.name,stem);
      leaves=[];
    }
    function visit(node, current) {
      if (node.prime !== undefined) {
        const p=node.prime;
        if (node.children.length!==p || current.some(([q])=>q===p) || !primes.includes(p)) throw Error('bad split');
        node.children.forEach((child,r)=>visit(child,[...current,[p,r]]));
        forks.push({current,p});
        return;
      }
      if (node.type!=='weights') throw Error('bad leaf');
      const sites = node.sites.slice().sort((a,b)=>a[0]-b[0]), fixedPrimes = new Set(current.map(([q])=>q));
      const caps = primes.filter(p=>!fixedPrimes.has(p)).map(p=>{
        const bins = Array(p).fill(0);
        for (const [n,w] of sites) bins[n%p] += w;
        return [p, Math.max(...bins)];
      });
      if (sites.reduce((s,x)=>s+x[1],0)<=caps.reduce((s,x)=>s+x[1],0)) throw Error('unproved cap');
      const name=label(current), profile=literal(current.slice().reverse());
      const body = [
        `private def ${name}_phase : Profile := ${profile}`,
        `private def ${name}_sites : Profile := ${literal(sites)}`,
        `private def ${name}_caps : Profile := ${literal(caps)}`,
        `private theorem ${name}_check : BucketOK ${name}_phase ${name}_sites ${name}_caps = true :=`,
        '  by decide +kernel',
        `theorem ${name} : BlockedFromPrimes ${profile} :=`,
        `  blockedFromPrimes_of_leaf ${name}_phase ${name}_sites ${name}_caps`,
        `    (leafOK_of_bucketOK _ _ _ ${name}_check)`].join('\n');
      leaves.push({name,body});
      if (leaves.length===12) flushLeaves();
    }
    visit(piece.tree,fixed); flushLeaves();
    for (let i=0;i<forks.length;i+=12) {
      const stem=prefix+'J'+String(i/12).padStart(4,'0'),deps=new Set(),bodies=[];
      for(const {current,p} of forks.slice(i,i+12)) {
        let disjunction='(fun i : Fin 0 => Fin.elim0 i)';
        for(let r=p-1;r>=0;r--) {
          const child=label([...current,[p,r]]),owner=owners.get(child);
          if (!owner) throw Error('unproved child '+child);
          if (owner!==stem) deps.add(owner);
          disjunction=`(Fin.cases ${child} ${disjunction})`;
        }
        const name=label(current);
        if (owners.has(name)) throw Error('duplicate theorem '+name);
        bodies.push(`theorem ${name} : BlockedFromPrimes ${literal(current.slice().reverse())} :=\n`+
          `  blockedFromPrimes_of_all_residues _ ${p} (by decide)\n    ${disjunction}`);
        owners.set(name,stem);
      }
      emit(stem,['Spec139','Init.Data.Fin.Lemmas',...Array.from(deps).sort()],bodies,0,bodies.length);
    }
    const root=label(fixed);
    emit(prefix+'Root',[owners.get(root)],[`#print axioms ${ns}.${root}`]);
  }
  return allRows;
}

const here = fileURLToPath(new URL(".", import.meta.url));
const read = name => readFileSync(join(here, name), "utf8");
const hash = source => createHash("sha256").update(source).digest("hex");
const plan = JSON.parse(read("alignment-seven.json"));
const witness = JSON.parse(read("witness139.json"));
const manifest = JSON.parse(read("complete-integer.json"));
const checkDir = process.argv[2];
if (process.argv.length > 3) throw Error("expected at most one previously generated Lean directory");
const rows = new Map();

function retain(name, source) {
  if (checkDir && readFileSync(join(checkDir, name + ".lean"), "utf8") !== source) {
    throw Error("independent Lean source differs: " + name);
  }
}

function ordinary(name, source) {
  retain(name, source);
  rows.set(name, {module:name, sha256:hash(source), bytes:Buffer.byteLength(source),
    imports:Array.from(source.matchAll(/^import\s+([^\s]+)$/gm), m => m[1]), leaves:0, splits:0});
}

ordinary("WeightedCover", read("../finite-next/WeightedCover.lean"));
ordinary("Transport", read("../finite-next/Transport.lean"));
const temp = mkdtempSync(join(tmpdir(), "w843-alignment-"));
try {
  execFileSync(process.execPath,[join(here,"export-seven.mjs"),join(here,"alignment-seven.json"),
    join(here,"witness139.json"),temp]);
  const hashed = JSON.parse(read("seven-source-sha256.json"));
  const alignment = readFileSync(join(temp,"modules.txt"), "utf8").trim().split("\n").slice(2);
  for (const name of alignment) {
    const source = readFileSync(join(temp,name+".lean"),"utf8");
    if (hash(source) !== hashed[name+".lean"]) throw Error("alignment bytes changed: " + name);
    ordinary(name,source);
  }
} finally {
  rmSync(temp,{recursive:true,force:true});
}

for (const row of expandKernel139(plan,witness,name=>JSON.parse(read("pieces/"+name)),hash,retain)) {
  if (rows.has(row.module)) throw Error("repeated module " + row.module);
  rows.set(row.module,row);
}
ordinary("Bounds139",read("Bounds139.lean"));
ordinary("Exact139",read("Exact139.lean"));
const ordered=Array.from(rows.values());
const index=new Map(ordered.map((row,i)=>[row.module,i]));
for(const row of ordered) {
  for(const imported of row.imports) {
    if(index.has(imported)&&index.get(imported)>=index.get(row.module)) throw Error("invalid import order");
  }
}
const closure=new Set();
function include(name) {
  if(!rows.has(name)||closure.has(name)) return;
  closure.add(name);
  rows.get(name).imports.forEach(include);
}
include("Exact139");
if(closure.size!==rows.size) throw Error("disconnected proof module");
const leaves=ordered.reduce((s,r)=>s+r.leaves,0),splits=ordered.reduce((s,r)=>s+r.splits,0);
if(leaves!==manifest.weighted_leaves || splits!==manifest.explicit_source_classes.reduce((s,r)=>s+r.proof.splits,0)) {
  throw Error("weighted source count differs");
}
if(checkDir) {
  const actual=readFileSync(join(checkDir,"modules.txt"),"utf8").trim().split("\n");
  if(actual.join()!==Array.from(rows.keys()).join()) throw Error("original module list differs");
}
const result={modules:ordered.length,generated_lean_source_bytes:ordered.reduce((s,r)=>s+r.bytes,0),
  leaves,splits,endpoint_import_closure:closure.size,
  largest:ordered.slice().sort((a,b)=>b.bytes-a.bytes).slice(0,3).map(r=>[r.module,r.bytes]),rows:ordered};
process.stdout.write(JSON.stringify(result,null,2)+"\n");
