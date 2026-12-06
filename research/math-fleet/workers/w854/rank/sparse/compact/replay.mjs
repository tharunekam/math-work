import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {execFileSync} from 'node:child_process';
import {join} from 'node:path';
import {fileURLToPath} from 'node:url';

export function makeSparseSubmission(input, packet) {
  const modules=Object.fromEntries(Object.entries(input).map(([name,file])=>[name,file.s]));
  const order=['CompactDonor','CompactBands','WideRanks','SmallWheel','W854MeisselBridge','IndexedPairs','IndexedTable','SharedRanks','FixedRoughAnchors','FixedAbsoluteAnchors','PrimeRankInterval','RelativeWindows','SparseWindowCore','SparseAllWindows','Forward','Trajectory','SparseAllTrajectories'];
  modules.CompactBands=modules.CompactBands.split('\ntheorem step {')[0]+'\nend ForwardRanks854\n';
  modules.WideRanks=modules.WideRanks.split('\nnamespace ForwardRanks854.Table')[0];
  modules.FixedAbsoluteAnchors=modules.FixedAbsoluteAnchors.split('\ndef anchors :')[0]+'\nend W854.FixedAnchors\n';
  const bridge=modules.W854MeisselBridge;
  const head=bridge.slice(0,bridge.indexOf('def advance ('));
  const sums=bridge.slice(bridge.indexOf('private def contribution ('),bridge.indexOf('private theorem right_from_blocks'));
  const last=bridge.slice(bridge.indexOf('/-- Count semiprimes by summing'),bridge.indexOf('/-- Verify an absolute prime rank'));
  if(!sums.includes('join_sums') || !last.includes('joinSemiprimeParts')) throw Error('Unexpected decomposition of the Meissel source');
  modules.W854MeisselBridge=(head+sums+last+'end CompactRank10425Wheel\n').replace('and the donors credited in W854ShortPeriod','by VestigeClub, Physbuzz, Daniel Veljjanoski, rleshner and Genbox');
  const helper=`theorem readRow {origin start : ℕ} {rows : List (ℕ × ℕ)}
    (checked : Valid origin start rows) (i : ℕ) (hi : i < rows.length := by decide) :
    Fc 8192 (start + rows[i].1) = Fc 8192 origin + rows[i].2 :=
  checked _ (List.getElem_mem ..)

`;
  modules.SparseAllWindows=modules.SparseAllWindows.replace('def r0 :',helper+'def r0 :');
  const blocks=new Map();
  let index=0;
  for(const group of packet.windows) {
    for(const block of group.blocks) {
      blocks.set(index,block);
      index++;
    }
  }
  const simplifyRows=text=>text.replace(/\(c(\d+) \((\d+),(\d+)\) \(by decide\)\)/g,(_,no,delta,count)=>{
    const i=blocks.get(+no).rows.findIndex(([a,c])=>a===+delta&&c===+count);
    if(i<0)throw Error('missing row');
    return `(readRow c${no} ${i})`;
  });
  modules.SparseAllWindows=simplifyRows(modules.SparseAllWindows);
  let t=modules.SparseAllTrajectories;
  t=t.replace('private theorem later {x q r : ℕ} (h : Nat.primeCounting x = r) (order : x + 1 ≤ q)', 'private theorem later (q : ℕ) {x r : ℕ} (h : Nat.primeCounting x = r) (order : x + 1 ≤ q := by decide)');
  t=t.replace('private theorem early {x c : ℕ} (started : 8192 ≤ x+1) (small : x < 8192^2)\n    (h : Fc 8192 ((x+1)/2) = Fc 8192 0 + c)', 'private theorem early (x c : ℕ) (h : Fc 8192 ((x+1)/2) = Fc 8192 0 + c)\n    (started : 8192 ≤ x+1 := by decide) (small : x < 8192^2 := by decide)');
  t=t.replace(/private theorem (w\d+) \{q l : ℕ\} \(hq : 8192 ≤ q\) \(leq : q ≤ (\d+)\)\n    \(h : Fc 8192 \(q\/2\) = Fc 8192 (\d+) \+ l\)/g,(_,name,stop,origin)=>`private theorem ${name} (q l : ℕ) (h : Fc 8192 (q/2) = Fc 8192 ${origin} + l)\n    (hq : 8192 ≤ q := by decide) (leq : q ≤ ${stop} := by decide)`);
  t=t.replace(/later \(q := (\d+)\) (rank\d+) \(by decide\)/g,'later $1 $2')
     .replace(/early \(x := (\d+)\) \(c := (\d+)\) \(by decide\) \(by decide\)/g,'early $1 $2')
     .replace(/(w\d+) \(q := (\d+)\) \(l := (\d+)\) \(by decide\) \(by decide\)/g,'$1 $2 $3');
  modules.SparseAllTrajectories=simplifyRows(t);
  const isolated = 'set_option maxRecDepth 100000 in\nset_option maxHeartbeats 6000000 in\n';
  const deep = 'set_option maxRecDepth 250000 in\nset_option maxHeartbeats 0 in\n';
  const clearGlobal = src => src.replace(/^set_option (?:maxRecDepth 250000|maxHeartbeats 0)\n/gm,'');
  modules.SparseAllWindows=clearGlobal(modules.SparseAllWindows)
    .replace('theorem readRow',`private theorem seal {origin start : ℕ} (len initial : ℕ) (rows : List (ℕ × ℕ))
    (prev : Fc 8192 start = Fc 8192 origin + initial)
    (ok : checkRows (segTab start len smallPrimes) len initial rows = true := by decide +kernel)
    (cap : len ≤ 524286 := by decide) : Valid origin start rows :=
  segment rows cap prev ok

theorem readRow`)
    .replace(/theorem c(?=\d+ : Valid)/g,isolated+'theorem c')
    .replace(/segment \(S := (\d+)\) \(initial := (\d+)\) (r\d+) \(by decide\) ([^\n]+) \(by decide \+kernel\)/g,(_,len,initial,rows,prev)=>`seal ${len} ${initial} ${rows} ${prev}`);
  const relative = `private theorem fromUpper {b rank origin ending : ℕ}
    (anchor : Nat.primeCounting b = rank)
    (right : Fc 8192 ((b+1)/2) = Fc 8192 origin + ending)
    (q left : ℕ) (h : Fc 8192 (q/2) = Fc 8192 origin + left)
    (cut : 8192 ≤ q := by decide) (order : q ≤ b+1 := by decide) :
    rank - (ending-left) ≤ Nat.primeCounting' q :=
  lower_from_relative (k := 8192) (a := q) (b := b+1) (start := Fc 8192 origin)
    (by decide) cut order anchor.ge h right

`;
  const trajectory=clearGlobal(modules.SparseAllTrajectories);
  const begin=trajectory.indexOf('private theorem w1 '), finish=trajectory.indexOf('private def values16');
  if(begin<0 || finish<begin)throw Error('Missing window transfer declarations');
  const declarations=trajectory.slice(begin,finish);
  const transfers=[];
  const windows=[...declarations.matchAll(/private theorem (w\d+) [\s\S]*? (rank\d+)\.ge h (\(readRow c\d+ \d+\))/g)];
  if(windows.length!==packet.windows.filter(w=>w.anchor!==null).length)throw Error('Relative window count: '+windows.length);
  for(const [,name,anchor,row] of windows)transfers.push(`private abbrev ${name} := fromUpper ${anchor} ${row}`);
  modules.SparseAllTrajectories=(trajectory.slice(0,begin)+relative+transfers.join('\n')+'\n\n'+trajectory.slice(finish))
    .replace(/^(private (?:def values|theorem counts)|theorem slope)(?=\d+)/gm,deep+'$1');
  // Keeping the relative origin symbolic prevents simplification from evaluating
  // an absolute prefix with tens of millions of odd positions.
  const zeroRow = `theorem zeroRow (x : ℕ) : Fc 8192 x = Fc 8192 x + 0 :=
  (Nat.add_zero _).symm

`;
  let starts = 0, endpoints = 0;
  modules.SparseAllWindows = modules.SparseAllWindows
    .replace('private theorem seal',zeroRow+'private theorem seal')
    .replace(/(seal \d+ 0 r\d+) \(by simp\)/g,(_,call)=>{starts++;return call+' (zeroRow _)';});
  modules.SparseAllTrajectories = modules.SparseAllTrajectories
    .replace(/(w\d+ \d+ 0) \(by simp\)/g,(_,call)=>{endpoints++;return call+' (zeroRow _)';});
  if(starts!==packet.windows.length || endpoints!==packet.windows.filter(w=>w.anchor!==null).length)
    throw Error('Relative sieve origin count mismatch: '+starts+', '+endpoints);
  const imports=new Set(['OMAReductions.R_OeisA247824_conjecture_2_R2_H2_R1','Mathlib']);
  const sections=order.map(n=>{
    const body=modules[n].replace(/^import (\S+)\n/gm,(_,i)=>{if(!Object.hasOwn(modules,i))imports.add(i);return ''}).replace(/^#print axioms .*\n?/gm,'').trim();
    return `section\n\n${body}\n\nend`;
  });
  const credit=`/-! Lower bounds for the four slopes of the registered forward barrier.
The counterexample is due to Khai-Hoan Nguyen-Dang. The underlying reductions
are by @steveDOTdigital, @connoranderson and @Wrosoly. The segmented sieve is
due to @tushargupta-hy, the wheel includes the Colton sieve, and the
fixed-anchor count uses the Meissel identities credited below. -/`;
  return {source:[Array.from(imports).map(i=>'import '+i).join('\n'),credit,...sections].join('\n\n')+'\n',sizes:Object.fromEntries(order.map(n=>[n,modules[n].length]))};
}

export function loadModules() {
const root=execFileSync('git',['rev-parse','--show-toplevel'],{encoding:'utf8'}).trim();
const inputs={
  "FixedAbsoluteAnchors": [
    "research/math-fleet/workers/w854/rank/fixed-cut/FixedAbsoluteAnchors.lean",
    "779b87788c17e1d33cfb211a7a39ba50d4c3677b"
  ],
  "FixedRoughAnchors": [
    "research/math-fleet/workers/w854/rank/fixed-cut/FixedRoughAnchors.lean",
    "7bb46af5d249435bb0ffbeb8c7c923d28aeceb72"
  ],
  "SharedRanks": [
    "research/math-fleet/workers/w854/rank/fixed-cut/SharedRanks.lean",
    "d052892cb24a168e7727b85d79bc28360e50977c"
  ],
  "IndexedTable": [
    "research/math-fleet/workers/w854/rank/meissel/IndexedTable.lean",
    "b84b9eddd4ff80263d513d8de4869453034711fb"
  ],
  "WideRanks": [
    "research/math-fleet/workers/w854/rank/wide/WideRanks.lean",
    "aa991b12fff547100c375c9029dedbaef4ab6c78"
  ],
  "CompactDonor": [
    "research/math-fleet/workers/w854/rank/compact/CompactDonor.lean",
    "deca271935698975e276fa9ddd86b83007caa9fa"
  ],
  "W854MeisselBridge": [
    "research/math-fleet/workers/w854/rank/meissel/W854MeisselBridge.lean",
    "8a1d0d30c7b59101f7928367fa0e0fa2658d8679"
  ],
  "IndexedPairs": [
    "research/math-fleet/workers/w854/rank/meissel/IndexedPairs.lean",
    "2bfa6656475eb14f829747eec7662b39921833b6"
  ],
  "CompactBands": [
    "research/math-fleet/workers/w854/rank/compact/CompactBands.lean",
    "2faf217f23e489f82d722538f0313250a0b03c51"
  ],
  "W854ShortPeriod": [
    "research/math-fleet/workers/w854/rank/meissel/W854ShortPeriod.lean",
    "2690702812d958cf7d6a60798e584b0ffc1237a1"
  ],
  "SmallWheel": [
    "research/math-fleet/workers/w854/rank/meissel/SmallWheel.lean",
    "3e2f40f70414cbc50ad03d7f3ef3e173d3a50c5a"
  ],
  "PrimeRankInterval": [
    "research/math-fleet/workers/w854/rank/sparse/PrimeRankInterval.lean",
    "a4c419bf7465b26e0acd268325bead17bf242a0c"
  ],
  "RelativeWindows": [
    "research/math-fleet/workers/w854/rank/sparse/RelativeWindows.lean",
    "195a93abbfa78426ac1eb835f9d3b6c594a31059"
  ],
  "SparseWindowCore": [
    "research/math-fleet/workers/w854/rank/sparse/SparseWindowCore.lean",
    "0140b0d821ef8f9c6dfe819f007a86c9d765ff57"
  ],
  "SparseAllWindows": [
    "research/math-fleet/workers/w854/rank/sparse/SparseAllWindows.lean",
    "7e7d80fd3ff972ae439f21f23f3f2970475e0574"
  ],
  "Forward": [
    "research/math-fleet/workers/w854/lean/Forward.lean",
    "eab37c378df6351e6637bf374e018dfe8dd2b5f4"
  ],
  "Trajectory": [
    "research/math-fleet/workers/w854/lean/Trajectory.lean",
    "c657f0617c6ce575c648af03d9163142b3a37ae8"
  ],
  "SparseAllTrajectories": [
    "research/math-fleet/workers/w854/rank/sparse/SparseAllTrajectories.lean",
    "b18590f1f977d55536822ddd3aa5a0cbc0ef9396"
  ]
};
const modules={};
for(const [name,[path,blob]] of Object.entries(inputs)) {
  const full=join(root,path);
  if(execFileSync('git',['hash-object',full],{encoding:'utf8'}).trim()!==blob) throw Error('Source blob mismatch at '+path);
  modules[name]={s:readFileSync(full,'utf8')};
}
return modules;
}

if(process.argv[1]===fileURLToPath(import.meta.url)) {
const modules=loadModules();
const packet=JSON.parse(readFileSync(new URL('../8191-relative-windows.json',import.meta.url),'utf8'));
const expected=JSON.parse(readFileSync(new URL('size-and-scope.json',import.meta.url),'utf8'));
const {source}=makeSparseSubmission(modules,packet);
const physical=readFileSync(new URL('OeisA247824.conjecture_2.R2.H2.R1.H1.lean',import.meta.url),'utf8');
const digest=createHash('sha256').update(source).digest('hex');
if(source!==physical || digest!==expected.source_sha256 || Buffer.byteLength(source)!==expected.utf8_bytes) throw Error('Submission replay mismatch');
console.log(JSON.stringify({sha256:digest,bytes:Buffer.byteLength(source),target:expected.target}));
}
