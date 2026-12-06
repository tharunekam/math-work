/** Reproduce the requested ordinary Lean graph certificates from their audited numerical source. */
import {readFileSync,writeFileSync,mkdirSync} from "node:fs";
import {join} from "node:path";
import {createHash} from "node:crypto";

function makeRingModules(c, hash) {
  const n=c.order, which=c.marks[0]===16?10:c.marks[1]===16?9:c.marks[1];
  const tag="Ring"+n+"Case"+which, namespace="W402.ShortCycleBound."+tag;
  const tableBlock=24, blocksPerFile=8, rowsPerFile=tableBlock*blocksPerFile, proofUnit=8;
  const outputs=new Map(), ids=Array.from({length:n},(_,i)=>i);
  const list=xs=>"["+xs.join(", ")+"]", pair=e=>"("+Math.floor(e/n)+", "+(e%n)+")";
  const edgeList=es=>"["+es.map(e=>"("+e[0]+", "+e[1]+")").join(", ")+"]";
  function action(code,root,end) {
    if(!code)return ".ring 0 0 []";
    if(code>1048576 && c.permutations) {
      const permutation=Math.floor((code-1)/1048576), child=(code-1)%1048576;
      return ".copy "+child+" renaming"+permutation;
    }
    if(code>0)return ".previous "+(code-1);
    let num=-code,path=[];
    while(num){path.unshift(num%32-1);num=Math.floor(num/32)}
    return ".ring "+root+" "+end+" "+list(path);
  }
  const common=tag+"Common";
  const renamings=(c.permutations||[]).slice(1).map((p,i)=>"def renaming"+(i+1)+" : List ℕ := "+list(p)+"\n\n").join("");
  outputs.set(common,`import ShortenEighteen\n\nnamespace ${namespace}\n\ndef start : EdgeList := ${edgeList(c.ring)}\n\ntheorem registered_root : start = boundedRingEdges ${n} ${which} := by decide +kernel\n\n${renamings}end ${namespace}\n`);
  const blocks=Math.ceil(c.rows.length/tableBlock), groups=Math.ceil(blocks/blocksPerFile),dataNames=[];
  for(let g=0;g<groups;g++){
    const name=tag+"Data"+g;dataNames.push(name);
    let src="import "+common+"\n\nnamespace "+namespace+"\n\n";
    for(let b=g*blocksPerFile;b<Math.min(blocks,(g+1)*blocksPerFile);b++){
      src+="def data"+b+" : ℕ → SearchRow\n";
      const chunk=c.rows.slice(b*tableBlock,(b+1)*tableBlock);
      chunk.forEach((r,i)=>{
        const seen=ids.filter(j=>r.seen&(1<<j)),es=r.chords.length?list(r.chords.map(pair))+" ++ start":"start";
        const continuation=list(r.actions.map((code,j)=>action(code,r.pivot,j)));
        src+="  | "+i+" => ⟨"+n+", "+es+", "+r.pivot+", "+list(seen)+",\n      "+continuation+"⟩\n";
      });
      src+="  | _ => default\n\n";
    }
    outputs.set(name,src+"end "+namespace+"\n");
  }
  function balanced(lo,hi,leaf,op){if(hi-lo===1)return leaf(lo);const m=(lo+hi)>>1;return op(m,balanced(lo,m,leaf,op),balanced(m,hi,leaf,op))}
  const dispatch=balanced(0,blocks,b=>"data"+b+" offset",(m,l,r)=>"(if block < "+m+" then "+l+" else "+r+")");
  const bank=tag+"Bank";
  const head=dataNames.map(x=>"import "+x).join("\n")+"\n\nnamespace "+namespace+"\n\n";
  const extend=`theorem append {a l r : ℕ}
    (left : ∀ j : Fin l, shortRowValid table ${n} (a+j.val) = true)
    (right : ∀ j : Fin r, shortRowValid table ${n} ((a+l)+j.val) = true) :
    ∀ j : Fin (l+r), shortRowValid table ${n} (a+j.val) = true := by
  intro j
  by_cases low : j.val < l
  · exact left ⟨j.val, low⟩
  · have inside : j.val-l < r := by have := j.isLt; omega
    have step := right ⟨j.val-l, inside⟩
    change shortRowValid table ${n} ((a+l)+(j.val-l)) = true at step
    rwa [show (a+l)+(j.val-l)=a+j.val by omega] at step
`;
  outputs.set(bank,head+"def table (i : ℕ) : SearchRow :=\n  let block := i/"+tableBlock+"\n  let offset := i%"+tableBlock+"\n  if "+blocks+" ≤ block then default else\n    "+dispatch+"\n\n"+extend+"\nend "+namespace+"\n");
  const checks=[];
  for(let g=0;g<groups;g++){
    const name=tag+"Checks"+g;checks.push(name);
    let src="import "+bank+"\n\nnamespace "+namespace+"\n\n",first=g*rowsPerFile,stop=Math.min(c.rows.length,first+rowsPerFile),section=[];
    for(let a=first;a<stop;a+=proofUnit){
      const local="verified"+a;section.push(local);
      src+="set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\nprivate theorem "+local+
        " : ∀ j : Fin "+Math.min(proofUnit,stop-a)+", shortRowValid table "+n+" ("+a+"+j.val) = true := by decide +kernel\n\n";
    }
    const tree=balanced(0,section.length,i=>section[i],(_,a,b)=>"(append "+a+" "+b+")");
    src+="theorem segment"+g+" : ∀ j : Fin "+(stop-first)+", shortRowValid table "+n+" ("+first+"+j.val) = true :=\n  "+tree+"\n\nend "+namespace+"\n";
    outputs.set(name,src);
  }
  const tree=balanced(0,groups,g=>"segment"+g,(_,a,b)=>"(append "+a+" "+b+")");
  const source=checks.map(x=>"import "+x).join("\n")+"\n\nnamespace "+namespace+"\n\n"+
    "private theorem complete (i : Fin "+c.rows.length+") : shortRowValid table "+n+" i = true := by\n"+
    "  simpa only [Nat.zero_add] using "+tree+" i\n\n"+
    "theorem exclude : Excludes "+n+" "+which+" :=\n"+
    "  exclude_of_rows (count := "+c.rows.length+") (root := "+c.root+") table (by decide) rfl registered_root complete\n\n"+
    "end "+namespace+"\n\n#print axioms "+namespace+".exclude\n";
  outputs.set(tag,source);
  const meta=Array.from(outputs,([module,source])=>({module,bytes:Buffer.byteLength(source, "utf8"),sha256:hash(source)}));
  return {outputs,meta,tag};
}

const [worker,directory,out,tag,mode]=process.argv.slice(2);
if (mode && mode!=="orbits") throw Error("unknown certificate family");
if (!worker || !directory || !out) throw Error("usage: node render_bounded_ring_modules.mjs WORKER CERTIFICATES OUTPUT [CASE]");
const expected=JSON.parse(readFileSync(join(worker,mode==="orbits"?"checker/orbit-ring-modules.json":"checker/bounded-ring-modules.json"),"utf8"));
const hash=s=>createHash("sha256").update(s,"utf8").digest("hex");
mkdirSync(out,{recursive:true});
const selected=tag ? expected.filter(r=>r.tag===tag) : expected;
if (!selected.length) throw Error("unknown bounded ring case");
for (const row of selected) {
  const base=[row.order,...row.marks].join("-");
  const raw=readFileSync(join(directory,base+".json"),"utf8");
  if (hash(raw)!==row.certificate_sha256) throw Error("numerical certificate mismatch: "+base);
  const bank=makeRingModules(JSON.parse(raw),hash);
  if (bank.tag!==row.tag || bank.meta.length!==row.modules ||
      hash(JSON.stringify(bank.meta))!==row.manifest_sha256) throw Error("Lean source manifest mismatch: "+row.tag);
  for (const [name,source] of bank.outputs) writeFileSync(join(out,name+".lean"),source);
  writeFileSync(join(out,row.tag+".manifest.json"),JSON.stringify(bank.meta,null,2)+"\n");
  console.log("W402_RING_SOURCES "+JSON.stringify(row));
}
