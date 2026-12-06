import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {loadModules, makeSparseSubmission} from '../compact/replay.mjs';

function buildPacket(best) {
 const prime=[];for(let x=2;x<=8191;x++)if(!prime.some(p=>p*p<=x&&x%p===0))prime.push(x);
 const limits=[1868322,5439831,13035617,30841311],input=best.paths,anchors=new Map(best.anchors),by=new Map();
 for(const [k,a,x,n,t,z]of input)if(t!=='left'){
 const key=t==='bootstrap'?null:z;if(!by.has(key))by.set(key,new Set());by.get(key).add(t==='bootstrap'?z:x);}
 const win=[],values=new Map();let samples=0,blocks=0,covered=0;
 for(const [anchor,queries]of [...by.entries()].sort((a,b)=>(a[0]??0)-(b[0]??0))){
 const sorted=[...queries].sort((a,b)=>a-b),lo=anchor===null?0:Math.floor((sorted[0]+1)/2),hi=Math.floor(((anchor??sorted.at(-1))+1)/2);
 const offsets=[...new Set(sorted.map(x=>Math.floor((x+1)/2)))].sort((a,b)=>a-b);
 const hits=new Map([[lo,0]]),g={id:anchor===null?'small':'a'+anchor,anchor,lo,hi,end:0,queries:[],blocks:[]};let value=0;
 for(let start=lo;start<hi;start+=524286){
  const length=Math.min(524286,hi-start),stop=start+length,mask=new Uint8Array(length);mask.fill(1);
  for(let i=1;i<prime.length;i++){const p=prime[i], residue=(p-1)/2;let first=(residue-start%p+p)%p;
   for(let j=first;j<length;j+=p)mask[j]=0;}
  const positions=offsets.filter(t=>t>start&&t<stop);positions.push(stop);const row={start,len:length,initial:value,rows:[]};let cursor=0;
  for(const t of positions){for(;cursor<t-start;cursor++)value+=mask[cursor];row.rows.push([t-start,value]);hits.set(t,value);}
  samples+=row.rows.length;blocks++;g.blocks.push(row);
 }
 g.end=value;g.queries=sorted.map(x=>[x,hits.get(Math.floor((x+1)/2))]);if(g.queries.some(row=>row[1]===undefined))throw Error('Missing prefix');covered+=hi-lo;win.push(g);values.set(anchor,{g,hits:new Map(g.queries)});
 }
 let previous={},counts={};for(const[k,a,x,n,t,z]of input){const start=previous[k]??1;
 if(start!==a||x!==k*(a+1322164)-20868474||n<=a)throw Error('Malformed forward path');
 let floor;if(t==='left'){if(z>x)throw Error('Wrong monotone direction');floor=anchors.get(z)}
 else if(t==='bootstrap'){if(z>x||z>=8192**2||z<8191)throw Error('Bootstrap domain');floor=values.get(null).hits.get(z)+1027}
 else{if(z<x)throw Error('Wrong interval direction');const w=values.get(z);floor=anchors.get(z)-(w.g.end-w.hits.get(x));}
 if(floor!==n-1)throw Error('Window rank mismatch '+[k,a,x,n,t,z,floor]);previous[k]=n;counts[k]=(counts[k]||0)+1;
 }
 if(limits.some((v,i)=>previous[16+i]<v)||Object.values(counts).some(n=>n>850))throw Error('range');
 if(covered!==best.oddIndices)throw Error('incorrect cost');
 return {source:'aa0422f4b09efb2f5079abd00c67f4c745535e5c',terminal_ranks:limits,cutoff:8192,pi_before_cut:1028,covered_odd_indices:covered,blocks,certified_offsets:samples,anchors:best.anchors,trajectories:input,windows:win};
}

function generateRelativeCertificates(data) {
 const rows=[],witness=new Map(),ranks=new Map(data.anchors);let index=0;
 rows.push('import SparseWindowCore','','namespace W854.SparseAllWindows','open H2SegT W854.SparseWindows','','set_option maxRecDepth 250000','set_option maxHeartbeats 0','');
 for(const g of data.windows) {
  const ref=new Map([[g.lo,'(by simp)']]);let prior='(by simp)';
  for(const b of g.blocks) {
   const n=index++;rows.push(`def r${n} : List (ℕ × ℕ) := [${b.rows.map(([o,c])=>`(${o},${c})`).join(',')}]`,
    `theorem c${n} : Valid ${g.lo} ${b.start} r${n} :=`,
    `  segment (S := ${b.len}) (initial := ${b.initial}) r${n} (by decide) ${prior} (by decide +kernel)`,'');
   for(const[o,c]of b.rows)ref.set(b.start+o,`(c${n} (${o},${c}) (by decide))`);
   prior=ref.get(b.start+b.len);if(!prior)throw Error('Segment does not close');
  }
  witness.set(g.anchor,{g,values:new Map(g.queries),ref,right:prior});
 }
 rows.push('end W854.SparseAllWindows','');
 const t=['import SparseAllWindows','import FixedAbsoluteAnchors','import Trajectory','','namespace W854.SparseTrajectory','open H2SegT W854.SparseAllWindows W854.SparseWindows W854.SparseRanks W854.FixedAnchors W854.Forward','','set_option maxRecDepth 250000','set_option maxHeartbeats 0','',
 "private theorem later {x q r : ℕ} (h : Nat.primeCounting x = r) (order : x + 1 ≤ q) :",
 "    r ≤ Nat.primeCounting' q := by","  change Nat.primeCounting' (x + 1) = r at h","  exact h.ge.trans (Nat.monotone_primeCounting' order)",'',
 "private theorem extend {x q r : ℕ} (h : r ≤ Nat.primeCounting' x) (order : x ≤ q) :",
 "    r ≤ Nat.primeCounting' q := h.trans (Nat.monotone_primeCounting' order)",'',
 'private theorem early {x c : ℕ} (started : 8192 ≤ x+1) (small : x < 8192^2)',
 '    (h : Fc 8192 ((x+1)/2) = Fc 8192 0 + c) :',"    c + 1028 - 1 ≤ Nat.primeCounting' (x+1) :=",'  (bootstrap started small h).ge',''];
 const groups=new Map(data.windows.map((g,i)=>[g.anchor,i]));
 for(const [i,g]of data.windows.entries())if(g.anchor!==null) {
  const z=g.anchor,rank=ranks.get(z);t.push(`private theorem w${i} {q l : ℕ} (hq : 8192 ≤ q) (leq : q ≤ ${z+1})`,
   `    (h : Fc 8192 (q/2) = Fc 8192 ${g.lo} + l) :`,`    ${rank} - (${g.end} - l) ≤ Nat.primeCounting' q :=`,
   `  lower_from_relative (k := 8192) (b := ${z+1}) (start := Fc 8192 ${g.lo})`,
   `    (left := l) (right := ${g.end}) (by decide) hq leq rank${z}.ge h ${witness.get(z).right}`,'');
 }
 for(let k=16;k<=19;k++) {
  const path=data.trajectories.filter(a=>a[0]===k),terms=path.map(([,a,x,n,method,z])=>{
   if(method==='left')return `later (q := ${x+1}) rank${z} (by decide)`;
   const w=witness.get(method==='bootstrap'?null:z),point=method==='bootstrap'?z:x,c=w.values.get(point),cert=w.ref.get(Math.floor((point+1)/2));
   if(c===undefined||!cert)throw Error('Missing row '+point);
   if(method==='window')return `w${groups.get(z)} (q := ${x+1}) (l := ${c}) (by decide) (by decide) ${cert}`;
   const h=`early (x := ${z}) (c := ${c}) (by decide) (by decide) ${cert}`;
   return x===z?h:`extend (q := ${x+1}) (${h}) (by decide)`;
  });
  t.push(`private def values${k} : List ℕ := [${path.map(a=>a[3]).join(',')}]`,'',
   `private theorem counts${k} : AllRanks (requirements ${k} 1 values${k}) :=`,`  ⟨${terms.join(',\n   ')}, trivial⟩`,'',
   `theorem slope${k} : ${data.terminal_ranks[k-16]} ≤ (step ${k})^[850] 1 :=`,
   `  certified values${k} (fromRanks ${k} values${k} (by decide +kernel) (allRanks_sound counts${k}))`,
   '    (by decide +kernel) (by decide +kernel)','');
 }
 t.push('end W854.SparseTrajectory','','theorem OMA.solution : OMA.R_OeisA247824_conjecture_2_R2_H2_R1.H1 := by','  intro k hlo hhi','  interval_cases k',...[16,17,18,19].map(k=>`  · exact W854.SparseTrajectory.slope${k}`),'','#print axioms OMA.solution','');
 return {windows:rows.join('\n'),trajectory:t.join('\n')};
}

const read = path => readFileSync(new URL(path,import.meta.url),'utf8');
const best = JSON.parse(read('../selective-relative-windows.json')).best;
const packet = buildPacket(best);
if (JSON.stringify(packet) !== read('../selective-sieve-packet.json').trim()) throw Error('Segmented sieve differs from the pinned data');
const modules = loadModules();
const derived = generateRelativeCertificates(packet);
modules.SparseAllWindows.s = derived.windows;
modules.SparseAllTrajectories.s = derived.trajectory;
const source = makeSparseSubmission(modules,packet).source;
const manifest = JSON.parse(read('manifest.json'));
const official = read('OeisA247824.conjecture_2.R2.H2.R1.H1.lean');
if (source !== official || Buffer.byteLength(source) !== manifest.utf8_bytes) throw Error('Lean source differs');
const digest = createHash('sha256').update(source).digest('hex');
if (digest !== manifest.source_sha256) throw Error('Lean digest differs');
console.log(JSON.stringify({sha256:digest,bytes:Buffer.byteLength(source),masks:packet.blocks,odd_indices:packet.covered_odd_indices}));
