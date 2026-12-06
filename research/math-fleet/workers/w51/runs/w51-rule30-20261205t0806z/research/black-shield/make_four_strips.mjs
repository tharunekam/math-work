import {readFile,writeFile} from 'node:fs/promises';
import {join} from 'node:path';

// Choose the shortest strip that proves each universal driver word.
// Every generated transition supplies a destination index for each exterior bit.
function warmed(K,suffixes,limit,k){const S=1<<K,mask=S-1,far=S>>>1,seen=new Uint32Array(S);let stamp=0,visits=0;function step(rows,c){stamp++;const ys=[];visits+=rows.length;for(const x of rows){const y=(((x<<1)|c)^(x|(x>>>1)))&mask;if(seen[y]!==stamp){ys.push(y);seen[y]=stamp}if((x&far)===0&&seen[y^far]!==stamp){ys.push(y^far);seen[y^far]=stamp}}return ys}const need=new Set(suffixes.map(gs=>limit-gs.reduce((v,g)=>v+g,gs.length)));if(Math.min(...need)<0)throw Error("Earlier threshold too low");const stages=[];const width=2*k,base=Array.from({length:width},(_,j)=>j%2*2**j).reduce((a,b)=>a+b,0);let states=Array.from({length:S/2**width},(_,i)=>i*2**width+base);for(let j=9*k;j<=Math.max(...need);j++){if(need.has(j))stages[j]=states;let ns=step(states,1);if(ns.length===states.length){for(let k=j;k<=Math.max(...need);k++)if(need.has(k))stages[k]=states;break}states=ns}
 const work=[];for(let i=0;i<suffixes.length;i++){const gs=suffixes[i],d=limit-gs.reduce((v,g)=>v+g,gs.length);work.push([d,...gs])}work.sort((a,b)=>{for(let j=0;j<a.length;j++)if(a[j]!==b[j])return a[j]-b[j];return 0});let prev=[],saved=[],yes=0,no=[],fnv=2166136261;for(const w of work){let common=0;while(common<w.length&&w[common]===prev[common])common++;let vec=common?saved[common-1]:stages[w[0]];if(!common){saved[0]=vec;common=1}for(let j=common;j<w.length;j++){vec=step(vec,0);for(let k=0;k<w[j];k++)vec=step(vec,1);saved[j]=vec}const bit=vec[0]&1;if(vec.some(q=>(q&1)!==bit))no.push(w);else yes++;prev=w;fnv=Math.imul(fnv^(vec.length*4+bit),16777619)>>>0}return{width:K,limit,suffixes:work.length,yes,no,visits,fnv:fnv.toString(16),warm_pairs:k}}

function varied(K,all){const S=2**K,far=S>>>1,mask=S-1,stamp=new Uint32Array(S);let gen=0;function image(rows,c){gen++;const out=[];for(const x of rows){const y=(((x<<1)|c)^(x|(x>>>1)))&mask,z=y^((x&far)?0:far);if(stamp[y]!==gen){out.push(y);stamp[y]=gen}if(stamp[z]!==gen){out.push(z);stamp[z]=gen}}return out.sort((a,b)=>a-b)}const initial=Array.from({length:S/64},(_,i)=>64*i+42),sets=[initial],ids=new Map([[initial.join(","),0]]),next=new Map(),edges=[],templates=[];const word=gs=>gs.flatMap((g,i)=>[...(i?[0]:[]),...Array(g).fill(1)]);function run(gs){const [d,...tail]=gs;let u=0,path=[];for(const c of word([d-27,...tail])){const key=u*2+c;let e=next.get(key);if(e===undefined){const out=image(sets[u],c),str=out.join(",");let v=ids.get(str);if(v===undefined){v=sets.length;sets.push(out);ids.set(str,v)}e=edges.length;next.set(key,e);edges.push([u,c,v])}path.push(e);u=edges[e][2]}let val=sets[u][0]&1;if(!sets[u].every(x=>(x&1)===val))val=-1;return {gs,path,u,val}}for(const [a,b,c] of all){const d=81-(a+b+c+3);let x=run([d,a,b,c]);if(x.val<0){const wide=run([d+1,a,b,c]),second=run([d,a,b,c,d,a,b,c]);if(wide.val<0||second.val<0)throw Error("No warm cover");templates.push({...wide,name:"four_"+a+"_"+b+"_"+c},{...second,name:"repeat_"+d+"_"+a+"_"+b+"_"+c});}else templates.push({...x,name:"four_"+a+"_"+b+"_"+c})}return{sets,edges,templates}}

function emitWidths(groups,table,varied){const modules=[],catalog=new Map(),forceFiles=[];let pieces=0,joins=0;const steps=[];function pack(v,bits){let x=0n;for(let i=v.length-1;i>=0;i--)x=(x<<BigInt(bits))+BigInt(v[i]);return "0x"+x.toString(16)}for(const [K,words]of groups){if(!words.length)continue;const p=varied(K,words),tag="W51.Warm"+K,base="W51FourWidth"+K,n=K-1,open="open W51.StripTemplates";const rows=["import W51StripWarmup","","namespace "+tag,open,"","def s0 : Code := W51.StripWarmup.warmed "+n];for(let i=1;i<p.sets.length;i++)rows.push(`def s${i} : Code := W51.WideStrip.packed ${K} ${p.sets[i].length} ${pack(p.sets[i],K)}`);rows.push("","#print axioms s0","end "+tag,"");modules.push({name:base+"Rows",source:rows.join("\n")});const edgeGroups=[];let block=[],cost=0;for(let e=0;e<p.edges.length;e++){const count=p.sets[p.edges[e][0]].length;if(cost+count>16000&&block.length){edgeGroups.push(block);block=[];cost=0}block.push(e);cost+=count}if(block.length)edgeGroups.push(block);
 const index=p.sets.map(a=>new Map(a.map((x,j)=>[x,j]))),edgeFiles=[];for(const [part,edges]of edgeGroups.entries()){const nm=base+"Edges"+part,lines=["import "+base+"Rows","","namespace "+tag,open,"","set_option maxHeartbeats 0","set_option maxRecDepth 100000",""];for(const e of edges){const [u,c,v]=p.edges[e],b=Boolean(c),ids=[];for(const x of p.sets[u])for(let z=0;z<2;z++){const y=(((x<<1)|c)^(x|((x+z*2**K)>>>1)))&(2**K-1),j=index[v].get(y);if(j===undefined)throw Error("Missing destination");ids.push(j)}lines.push(`private def links${e} : Nat := ${pack(ids,K)}`);const expr=`W51.WideStrip.arrow ${n} s${u} s${v} ${b} links${e}`;let counter=0;function check(start,size){if(size<=128){pieces++;const name="c"+e+"_"+counter++;lines.push(`private theorem ${name} : ∀ i : Fin ${size}, ${expr} (${start}+i.val) := by decide +kernel`);return name}const lo=size>>1,hi=size-lo,l=check(start,lo),h=check(start+lo,hi),name="j"+e+"_"+counter++;joins++;lines.push(`private theorem ${name} : ∀ i : Fin ${size}, ${expr} (${start}+i.val) :=\n  join_checks (${expr}) (start := ${start}) (left := ${lo}) (right := ${hi}) ${l} ${h}`);return name}const proof=check(0,p.sets[u].length);lines.push(`theorem e${e} : W51.WideStrip.linked ${n} s${u} s${v} ${b} :=\n  W51.WideStrip.checked ${n} s${u} s${v} ${b} links${e} (fun i => by simpa only [Nat.zero_add] using ${proof} i)`,`#print axioms e${e}`,"")}lines.push("end "+tag,"");modules.push({name:nm,source:lines.join("\n")});edgeFiles.push(nm)}
 for(let start=0;start<p.templates.length;start+=80){const nm=base+"Paths"+Math.floor(start/80),lines=edgeFiles.map(q=>"import "+q);lines.push("","namespace W51.FourStripForces","open "+tag+" W51.StripTemplates","","set_option maxHeartbeats 0","set_option maxRecDepth 100000","");const used=new Set();for(const w of p.templates.slice(start,start+80)){const key="o"+w.u+"_"+w.val+"_"+K;if(!used.has(key)){lines.push(`private theorem ${key} : observes s${w.u} ${Boolean(w.val)} := by\n  unfold observes; decide +kernel`);used.add(key)}let path=`(W51.WideStrip.Walk.nil s${w.u})`;for(let i=w.path.length-1;i>=0;i--)path=`(W51.WideStrip.Walk.cons e${w.path[i]} ${path})`;const tail="["+w.gs.slice(1).join(",")+"]";lines.push(`theorem ${w.name} : Forces (word ${w.gs[0]} ${tail}) ${Boolean(w.val)} :=\n  W51.StripWarmup.force_word (n := ${n}) (d := ${w.gs[0]-27}) (tail := ${tail}) (by decide) ${path} ${key}`,`#print axioms ${w.name}`,"");catalog.set(w.name,[...w.gs,w.val]);}lines.push("end W51.FourStripForces","");modules.push({name:nm,source:lines.join("\n")});forceFiles.push(nm)}
 steps.push({width:K,sets:p.sets.length,edges:p.edges.length,templates:p.templates.length,edge_files:edgeFiles.length})}
 return{modules,steps,catalog,forceFiles,pieces,joins}}

function combineFour(table,refs,files){const modules=[],caseFiles=[];for(const r of table.small){const c=r.gap,name="W51FourLast"+c,ls=files.map(f=>"import "+f);ls.push("import W51SparseForces","", "namespace W51.FourStripBounds","open W51.SparseGapRules W51.SparseWindows W51.StripTemplates","open W51.SparseForces W51.FourStripForces","","set_option maxHeartbeats 0","set_option maxRecDepth 100000","");for(const [b,A,bit]of r.pairs){ls.push(`private theorem prior_${b}_${c} (d a : Nat) (large : 82≤d+a+${b}+${c}+4) :
    Known (cycle [d,a,${b},${c}]++cycle [d,a,${b},${c}]) := by
  by_cases enough : ${A}≤a
  · exact twice _ (prepend_gap d _ (from_run ${A} a [${b},${c}] ${Boolean(bit)} enough three_${b}_${c}))
  have choice : ${Array.from({length:A},(_,a)=>"a="+a).join(" ∨ ")} := by omega
  rcases choice with ${Array(A).fill("rfl").join("|")}`);for(let a=0;a<A;a++){const id=`four_${a}_${b}_${c}`,z=refs.get(id);if(!z||z.length!==5)throw Error("Missing ordinary driver "+id);const cutoff=z[0],bit=Boolean(z.at(-1)),d=81-(a+b+c+3);if(cutoff===d){ls.push(`  · exact twice _ (from_run ${cutoff} d [${a},${b},${c}] ${bit} (by omega) ${id})`)}else{const rid=`repeat_${d}_${a}_${b}_${c}`,repeat=refs.get(rid);if(cutoff!==d+1||!repeat)throw Error("Missing repeated driver");ls.push(`  · by_cases strong : ${cutoff}≤d
    · exact twice _ (from_run ${cutoff} d [${a},${b},${c}] ${bit} strong ${id})
    · have one : d=${d} := by omega
      subst d
      exact twice_from_word ${d} [${a},${b},${c}] ${Boolean(repeat.at(-1))} ${rid}`)}}ls.push("")}ls.push(`theorem four_end_${c} (d a b : Nat) (large : 82≤d+a+b+${c}+4) :
    Known (cycle [d,a,b,${c}]++cycle [d,a,b,${c}]) := by
  by_cases before : ${r.prior}≤b
  · exact twice _ (prepend_gap d _ (prepend_gap a _ (from_run ${r.prior} b [${c}] ${Boolean(r.value)} before two_${c})))
  have parts : ${r.pairs.map(([b])=>"b="+b).join(" ∨ ")} := by omega
  rcases parts with ${r.pairs.map(()=>"rfl").join("|")}`);for(const [b]of r.pairs)ls.push(`  · exact prior_${b}_${c} d a large`);ls.push(`#print axioms four_end_${c}`,"end W51.FourStripBounds","");modules.push({name,source:ls.join("\n")});caseFiles.push(name)}
 const end=caseFiles.map(f=>"import "+f);end.push("","namespace W51.FourStripBounds","open W51.SevenHistory W51.StripTemplates W51.SparseWhiteExtremal W51.SparseGapRules W51.SparseWindows","","private theorem four_gaps (xs : List Nat) (eq : xs.length=4) : ∃ d a b c, xs=[d,a,b,c] := by","  cases xs with","  | nil => simp at eq","  | cons d xs =>","    cases xs with","    | nil => simp at eq","    | cons a xs =>","      cases xs with","      | nil => simp at eq","      | cons b xs =>","        cases xs with","        | nil => simp at eq","        | cons c xs =>","          cases xs with","          | nil => exact ⟨d,a,b,c,rfl⟩","          | cons z xs => simp at eq","","theorem four_long (d a b c : Nat) (large : 82≤d+a+b+c+4) :","    Known (cycle [d,a,b,c]++cycle [d,a,b,c]) := by","  by_cases long : 9≤c","  · exact twice _ (prepend_gap d _ (prepend_gap a _ (prepend_gap b _ (from_run 9 c [] false long last_nine))))","  have parts : "+table.small.map(q=>"c="+q.gap).join(" ∨ ")+" := by omega","  rcases parts with "+table.small.map(()=>"rfl").join("|"));for(const r of table.small)end.push(`  · exact four_end_${r.gap} d a b large`);end.push(`
theorem period_le_eighty_one (s : Nat → Int → Bool) (start : ∀ i, s 0 i=decide (i=0))
    (update : Evolves s) (T P : Nat) (positive : 0<P)
    (clock : ∀ t, T≤t → s (t+P) 0=s t 0) (four : count (fun t => s t 0) T P=4) :
    P≤81 := by
  obtain ⟨rs,n,len,miss⟩ := uncovered_cycle s start update T P positive clock
  obtain ⟨d,a,b,c,rfl⟩ := four_gaps rs (n.trans four)
  have size : P=d+a+b+c+4 := by simp [cycle,word,more] at len; omega
  by_cases small : P≤81
  · exact small
  · exact False.elim (miss (four_long d a b c (by omega)))

#print axioms four_long
#print axioms period_le_eighty_one
end W51.FourStripBounds
`);modules.push({name:"W51FourStripComplete",source:end.join("\n")});return modules}

const directory=process.argv[2];
if (!directory) throw Error('Pass the generated Lean source directory');
const table=JSON.parse(await readFile(new URL('strip-template-plan.json',import.meta.url),'utf8')).thresholds;
let remaining=[];
for (const row of table.small) for (const [b,cutoff] of row.pairs)
  for (let a=0;a<cutoff;a++) remaining.push([a,b,row.gap]);
const groups=[];
for(let K=6;K<=16;K++) {
  const result=warmed(K,remaining,81,3);
  const pending=result.no.map(w=>w.slice(1));
  const missing=new Set(pending.map(g=>g.join(',')));
  groups.push([K,remaining.filter(g=>!missing.has(g.join(',')))]);
  remaining=pending;
}
if (remaining.length!==4) throw Error('Unexpected exceptional suffix count');
groups.find(([K])=>K===15)[1].push(...remaining);
const proof=emitWidths(groups,table,varied);
const conclusions=combineFour(table,proof.catalog,proof.forceFiles);
for (const m of proof.modules.concat(conclusions)) await writeFile(join(directory,m.name+'.lean'),m.source);
console.log(JSON.stringify({groups:proof.steps,pieces:proof.pieces,joins:proof.joins,modules:proof.modules.length+conclusions.length}));
