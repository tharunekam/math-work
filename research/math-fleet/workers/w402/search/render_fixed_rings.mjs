/** Render the ordinary Lean proof of each finite fixed-order graph certificate. */
import {createHash} from "node:crypto";
import {readFileSync,writeFileSync,mkdirSync} from "node:fs";
import {join} from "node:path";

function renderFixed(c,hash){
 const n=c.order,mk=c.marks.length,cp=c.permutations.length,tag="Fixed"+n+"Case"+(mk?c.marks[0]===0?"On":"Off":"Zero"),ns="W402.FixedRing."+tag;
 const bankSize=20,blocksPerModule=6,count=c.rows.length,blocks=Math.ceil(count/bankSize),groups=Math.ceil(blocks/blocksPerModule),files=new Map();
 const list=xs=>"["+xs.join(", ")+"]",pair=([x,y])=>"("+x+", "+y+")",edge=e=>pair([Math.floor(e/n),e%n]);
 const bal=(lo,hi,leaf,node)=>{if(hi-lo===1)return leaf(lo);let mid=(lo+hi)>>1;return node(mid,bal(lo,mid,leaf,node),bal(mid,hi,leaf,node))};
 function closed(open,body,end=""){return open+"\n\nnamespace "+ns+"\n\n"+body+"\nend "+ns+"\n"+end}
 const opts="set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n";
 let packed=c.permutations.map(p=>{let z=0n;for(let i=p.length-1;i>=0;i--)z=z*32n+BigInt(p[i]);return "0x"+z.toString(16)});
 const common=tag+"Common",dbank=tag+"Bank",data=[],checks=[];
 let permSrc="def start : EdgeList := "+list(c.ring.map(pair))+"\n\ndef permWord (k : ℕ) : ℕ :=\n  "+bal(0,cp,i=>packed[i],(mid,l,r)=>"(if k < "+mid+" then "+l+" else "+r+")")+"\n\ndef perm (k j : ℕ) : ℕ := if k = 0 then j else (permWord k >>> (5*j)) &&& 31\n\n";
 permSrc+="private abbrev permProperty (i : ℕ) : Prop := permOK "+n+" "+mk+" start (perm i) = true\n\n";
 let permThm=[];for(let i=0;i<cp;i+=4){const name="goodPerm"+i;permThm.push(name);permSrc+=opts+"private theorem "+name+" : ∀ j : Fin "+Math.min(4,cp-i)+", permProperty ("+i+"+j.val) := by decide +kernel\n\n"}
 const join=(names,prop="valid")=>bal(0,names.length,i=>names[i],(_,l,r)=>"(append_checks (P := "+prop+") "+l+" "+r+")");
 permSrc+="theorem permutations (j : Fin "+cp+") : permOK "+n+" "+mk+" start (perm j.val) = true := by\n  have checked : permProperty (0+j.val) := "+join(permThm,"permProperty")+" j\n  simpa only [permProperty, Nat.zero_add] using checked\n";
 files.set(common,closed("import FixedRing\nimport FixedRingNames",permSrc));
 function action(v){if(!v)return ".earlier 0 0";if(v>0){let q=v-1;return ".earlier "+(q%1048576)+" "+Math.floor(q/1048576)}let w=-v,a=[];while(w){a.unshift(w%32-1);w=Math.floor(w/32)}return ".cycle "+list(a)}
 for(let g=0;g<groups;g++){const mod=tag+"Data"+g;data.push(mod);let body="";for(let b=g*blocksPerModule;b<Math.min(blocks,(g+1)*blocksPerModule);b++){body+="def rows"+b+" : ℕ → Row\n";c.rows.slice(b*bankSize,(b+1)*bankSize).forEach((r,j)=>{const seen=Array.from({length:n},(_,i)=>i).filter(i=>r.seen&(1<<i));body+="  | "+j+" => ⟨"+list(r.chords.map(edge))+", "+r.pivot+", "+list(seen)+",\n      "+list(r.actions.map(action))+"⟩\n"});body+="  | _ => default\n\n"}files.set(mod,closed("import "+common,body))}
 const dispatch=bal(0,blocks,i=>"rows"+i+" offset",(mid,l,r)=>"(if block < "+mid+" then "+l+" else "+r+")");
 files.set(dbank,closed(data.map(m=>"import "+m).join("\n"),"def table (i : ℕ) : Row :=\n  let block := i/"+bankSize+"\n  let offset := i%"+bankSize+"\n  if "+blocks+" ≤ block then default else "+dispatch+"\n\nabbrev valid (i : ℕ) : Prop := rowOK "+n+" "+mk+" start table perm "+cp+" i = true\n"));
 for(let g=0;g<groups;g++){let name=tag+"Checks"+g,first=g*blocksPerModule*bankSize,stop=Math.min(count,(g+1)*blocksPerModule*bankSize);checks.push(name);let section=[],body="";for(let i=first;i<stop;i+=6){let id="check"+i;section.push(id);body+=opts+"private theorem "+id+" : ∀ j : Fin "+Math.min(6,stop-i)+", valid ("+i+"+j.val) := by decide +kernel\n\n"}body+="theorem segment"+g+" : ∀ j : Fin "+(stop-first)+", valid ("+first+"+j.val) :=\n  "+join(section)+"\n";files.set(name,closed("import "+dbank,body))}
 let body="private theorem verified (j : Fin "+count+") : rowOK "+n+" "+mk+" start table perm "+cp+" j.val = true := by\n  have checked : valid (0+j.val) := "+join(checks.map((_,i)=>"segment"+i))+" j\n  simpa only [valid,Nat.zero_add] using checked\n\n"+
 "theorem labelled {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]\n    (f : ℕ → V) (onto : ∀ w, ∃ j < "+n+", f j = w)\n    (inj : ∀ i < "+n+", ∀ j < "+n+", f i = f j → i = j)\n    (degree : ∀ j < "+n+", quota "+mk+" j ≤ G.degree (f j)) (ring : Holds G f start) :\n    SimpleGraph.cycleGraph 4 ⊑ G ∨ SimpleGraph.cycleGraph 8 ⊑ G := by\n  by_cases four : SimpleGraph.cycleGraph 4 ⊑ G\n  · exact Or.inl four\n  · right\n    by_contra eight\n    apply checked_rows G start table perm "+cp+" "+count+" permutations verified four eight "+c.root+" (by decide) f onto inj degree ring\n    change Holds G f []\n    intro e member\n    simp at member\n";
 let exported="#print axioms "+ns+".labelled\n";
 if(!mk){body+="\ntheorem cubic_floor {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]\n    (size : Fintype.card V = "+n+") (floor : ∀ v, 3 ≤ G.degree v)\n    (ring : SimpleGraph.cycleGraph 16 ⊑ G) : SimpleGraph.cycleGraph 4 ⊑ G ∨ SimpleGraph.cycleGraph 8 ⊑ G := by\n  obtain ⟨copy⟩ := ring\n  obtain ⟨f, onto, inj, base⟩ := named_cycle G (copy 0) ⟨copy⟩\n  rw [size] at onto inj\n  apply labelled G f onto inj (fun j _ => by simpa [quota] using floor (f j))\n  change Holds G f (consecutive 16)\n  exact base\n";exported+="#print axioms "+ns+".cubic_floor\n"}
 files.set(tag,closed(checks.map(m=>"import "+m).join("\n"),body,"\n"+exported));const sources=[...files].map(([module,s])=>({module,bytes:unescape(encodeURIComponent(s)).length,sha256:hash(s)}));return {tag,files,sources};
}

const [worker,numeric,out]=process.argv.slice(2);
const check=JSON.parse(readFileSync(join(worker,"checker/fixed19-zero.json"),"utf8"));
const raw=readFileSync(numeric,"utf8"), hash=s=>createHash("sha256").update(s).digest("hex");
if(hash(raw)!==check.certificate_sha256)throw Error("numerical certificate hash mismatch");
const result=renderFixed(JSON.parse(raw),hash);
if(result.tag!==check.tag || hash(JSON.stringify(result.sources))!==check.sources_sha256 ||
   JSON.stringify(result.sources)!==JSON.stringify(check.sources))throw Error("Lean module metadata changed");
mkdirSync(out,{recursive:true});
for(const [name,source] of result.files)writeFileSync(join(out,name+".lean"),source);
console.log(JSON.stringify({tag:result.tag,modules:result.sources.length,sha256:check.sources_sha256}));
