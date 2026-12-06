import {mkdir,readFile,writeFile} from "node:fs/promises";
import {join} from "node:path";
import {createHash} from "node:crypto";

function generate(name,w,gaps,maxLeaf=512) {
  const N=2**w, mask=N-1, bits=gaps.map(g=>"1"+"0".repeat(g-1)).join("")+"1";
  const initial=Array.from({length:N},(_,i)=>i), masks=[], stages=[];let prev=initial;
  const packed=xs=>[...xs].reduce((a,x)=>a|(1n<<BigInt(x)),0n);
  for(let i=0;i<bits.length;i++) {
    const next=new Set();
    for(const x of prev) for(let q=0;q<4;q++){
      const v=x+q*N,e=((v<<1)^(v|(v>>>1)))&(2*N-1);
      const z=(((e<<1)+1)^(e|(e>>>1)))&mask;
      if((z&1)===Number(bits[i])) next.add(z);
    }
    const save=packed(next);masks.push(save);
    stages.push({source:prev.length,target:next.size});prev=[...next];
  }
  if(prev.length)throw Error("strip still has an accepting row");
  const space="W51.Causal"+name, results=[];
  const data=name+"Data";let ls=["import W51SponsorCausalStrip","", "namespace "+space,"open Ruliology.CellularAutomata.Rule30GateTrapWords W51.SponsorCausalStrip","",
    "def word := gapWord ["+gaps.join(",")+"]","","def masks : Nat → Option Nat","  | 0 => none"];
  masks.forEach((m,i)=>ls.push("  | "+(i+1)+" => some 0x"+m.toString(16)));ls.push("  | _ => some 0","","def gate (i : Nat) := link "+w+" (masks i) (masks (i+1)) (word.getD i false)","","#print axioms gate","end "+space,"");
  results.push({name:data,source:ls.join("\n")});
  let total=0;
  for(let i=0;i<bits.length;i++){
    const stage=name+"Stage"+String(i).padStart(2,"0");let n=0;
    const ls=["import "+data,"","namespace "+space,"open W51.SponsorCausalStrip","","set_option maxRecDepth 32768","set_option maxHeartbeats 0",""];
    function split(lo,size) {
      const here="node"+i+"_"+n++, signature="Span (gate "+i+") "+lo+" "+size;
      if(i>0 && (masks[i-1]>>BigInt(lo)&((1n<<BigInt(size))-1n))===0n) {
        ls.push("private theorem "+here+" : "+signature+" := empty (by decide +kernel)");return here;
      }
      if(size<=maxLeaf) {ls.push("private theorem "+here+" : "+signature+" := by unfold Span; decide +kernel");return here}
      const h=size/2,a=split(lo,h),b=split(lo+h,h);
      ls.push("private theorem "+here+" : "+signature+" := join (a := "+h+") (b := "+h+") "+a+" "+b);return here;
    }
    const root=split(0,N);
    ls.push("","theorem checked"+i+" : Span (gate "+i+") 0 "+N+" := "+root,"","#print axioms checked"+i,"end "+space,"");
    results.push({name:stage,source:ls.join("\n")});stages[i].nodes=n;total+=n;
  }
  ls=results.slice(1).map(z=>"import "+z.name);ls.push("","namespace "+space,"open W51.SponsorCausalStrip Ruliology.CellularAutomata.Rule30GateTrapWords Ruliology.CellularAutomata.Rule30PeriodTwoSideways","",
    "theorem forbidden (R : Nat → Bool) (s : Nat) (late : 1≤s) : ¬Reads (u R) s word := by",
    "  refine excludes "+(w-1)+" word masks rfl rfl ?_ R s late","  intro u","  rcases u with ⟨i,hi⟩","  change i<"+bits.length+" at hi",
    "  have cases : "+[...bits].map((_,i)=>"i="+i).join(" ∨ ")+" := by omega",
    "  rcases cases with "+[...bits].map(()=>"h").join(" | "),...[...bits].map((_,i)=>"  · subst i; exact checked"+i),"",
    "#print axioms forbidden","end "+space,"");results.push({name,source:ls.join("\n")});return {results,stages,total,word:bits,source_width:w};
}

const [widthText,out,manifest]=process.argv.slice(2);
const entry=JSON.parse(await readFile(manifest,"utf8"))[widthText];
if(!entry||!out)throw Error("Supply width, output directory and pinned manifest");
const run=generate(entry.name,entry.width,[...entry.word].map(Number));
if(run.total!==entry.total_nodes||JSON.stringify(run.stages)!==JSON.stringify(entry.transitions))throw Error("Transition profile changed");
await mkdir(out,{recursive:true});
for(let i=0;i<run.results.length;i++){
  const f=run.results[i],pin=entry.files[i];
  if(f.name!==pin.name||Buffer.byteLength(f.source)!==pin.bytes||createHash("sha256").update(f.source).digest("hex")!==pin.sha256)throw Error("Source changed at "+f.name);
  await writeFile(join(out,f.name+".lean"),f.source);
}
console.log(JSON.stringify({width:entry.width,modules:run.results.length,nodes:run.total,final:run.stages.at(-1)}));
