#!/usr/bin/env node
"use strict";
// Reconstruct one exact child of the checked finite-43 reduction and replay its mathematical certificate.
const fs=require("node:fs"),path=require("node:path"),crypto=require("node:crypto");
const [repo,output,receipt]=process.argv.slice(2);
if(!repo||!output||!receipt)throw Error("Usage: node reproduce.cjs <math-work> <output.lean> <receipt.json>");
const sha=s=>crypto.createHash("sha256").update(s).digest("hex");
const contents=new Map();for(const f of require("./inputs.json")){const b=fs.readFileSync(path.join(repo,f.path));if(sha(b)!==f.sha256)throw Error("input digest "+f.path);contents.set(f.key,b.toString("utf8"));}
const load=k=>{if(!contents.has(k))throw Error("missing "+k);return contents.get(k);};
function makeOuterTable(frequency, witnesses){
  const all=new Map(witnesses.map(([q,d])=>[q,BigInt(d)]));
  const keys=Object.entries(frequency).filter(([q,n])=>n%2===1).map(([q,w])=>({q:BigInt(q),d:all.get(q),weight:Math.floor(w/2)}));
  if(keys.length!==1302||all.size!==keys.length)throw Error("incomplete positive key inventory");
  const owner=251n;
  const groups=Array.from({length:Number(owner)},(_,i)=>({i,rows:[]}));
  for(const row of keys){if(!(1n<row.d&&row.d<row.q&&row.q%row.d===0n))throw Error("bad proper factor");groups[Number(row.q%owner)].rows.push(row);}
  groups.sort((a,b)=>b.rows.length-a.rows.length||a.i-b.i);
  for(let size=1399;size<2300;size+=2){
    if(!Array.from({length:Math.floor(Math.sqrt(size))-1},(_,i)=>i+2).every(i=>size%i))continue;
    const slots=Array(size).fill(0n),offsets=Array(Number(owner)).fill(0);
    let complete=true;
    for(const group of groups){const residues=new Map();
      for(const r of group.rows){const k=Number(r.q/owner%BigInt(size));const h=residues.get(k);if(h&&h!==r.d){complete=false;break}residues.set(k,r.d);}
      if(!complete)break;
      let offset=-1,best=-1;
      for(let s=0;s<size;s++){
        let score=0,ok=true;for(const [r,d] of residues){const v=slots[(r+s)%size];if(v!==0n&&v!==d){ok=false;break}if(v===d)score++;}
        if(ok&&score>best){best=score;offset=s;if(score===residues.size)break;}
      }
      if(offset<0){complete=false;break;}
      offsets[group.i]=offset;for(const [r,d] of residues)slots[(r+offset)%size]=d;
    }
    if(!complete)continue;
    const mismatches=[];
    for(const [key,n] of Object.entries(frequency)){
      const q=BigInt(key),d=slots[Number((q/owner+BigInt(offsets[Number(q%owner)]))%BigInt(size))];
      const pos=d>1n&&d<q&&q%d===0n;if(pos!==(n%2===1)){if(!pos)throw Error("lost a positive");mismatches.push(key);}
    }
    return {owner:Number(owner),size,offsets,slots:slots.map(String),retained:mismatches,distinct_inputs:Object.keys(frequency).length,positive_keys:keys.length};
  }
  throw Error("could not place the proper divisor table");
}
function render61(input, priorChild, table) {
 const cut=(s,start,end,repl="")=>{const a=s.indexOf(start),b=s.indexOf(end,a+start.length);if(a<0||b<0||s.indexOf(start,a+1)>=0)throw Error("bad source marker "+start);return s.slice(0,a)+repl+s.slice(b)};
 const array=values=>{const rows=[];for(let i=0;i<values.length;i+=16)rows.push("  "+values.slice(i,i+16).join(","));return "#[\n"+rows.join(",\n")+"]";};
 const moduleStart="namespace MathFleet.W114.SmallForest",moduleEnd="end MathFleet.W114.SmallForest";
 const start=input.indexOf(moduleStart),end=input.indexOf(moduleEnd,start);
 if(start<0||end<0)throw Error("no SmallForest");
 let head=input.slice(0,start),body=input.slice(start,end);
 head=head.replace(/^import OMAReductions\.\S+/,priorChild.match(/^import OMAReductions\.\S+/m)[0]);
 const middle="/- W114's exact prime-61 stream. An entry can certify a composite only by a proper divisor. -/\n"+
 "private def prime61Offsets : Array ℕ := "+array(table.offsets)+"\n\n"+
 "private def prime61Factors : Array ℕ := "+array(table.slots)+"\n\n"+
 "private def prime61Divisor (q : ℕ) : ℕ :=\n"+
 "  let offset := (prime61Offsets[q % "+table.owner+"]?).getD 0\n"+
 "  (prime61Factors[(q / "+table.owner+" + offset) % "+table.size+"]?).getD 0\n\n"+
 "private def w47Residual (q : ℕ) : Bool :=\n"+
 "  let d := prime61Divisor q\n"+
 "  decide (1 < d ∧ d < q ∧ q % d = 0)\n\n";
 if(table.retained.length)throw Error("unexpected negative exception");
 head=cut(head,"/- Empirical hints only.","private def isComp (q",middle);
 head=cut(head,"private lemma not_prime_of_w47Residual","private lemma not_prime_of_isComp ",
 "private lemma not_prime_of_w47Residual {q : ℕ} (h : w47Residual q = true) : ¬ q.Prime := by\n"+
 "  have hd : 1 < prime61Divisor q ∧ prime61Divisor q < q ∧ q % prime61Divisor q = 0 :=\n"+
 "    of_decide_eq_true h\n"+
 "  exact compositeDivisor hd.1 hd.2.1 hd.2.2\n\n");
 head=cut(head,"private def primList :","private def P100 :");
 head=cut(head,"private def powMod (m :","private def smallComp (q :");
 head=cut(head,"private lemma prim_eq :","private lemma bound128_pow2 :");
 head=cut(head,"private lemma not_prime_of_isCompSlow","private lemma compositeDivisor");
 const idx=body.indexOf("private def s0 : Child");const tail=body.indexOf("theorem finish43");if(idx<0||tail<0)throw Error("no concrete rows");
 const stateMatches=[...body.matchAll(/^private def s(\d+) : Child := .*$/gm)], states=new Map(stateMatches.map(m=>[+m[1],m[0]]));
 const matches=[...body.slice(0,tail).matchAll(/^(?:set_option maxRecDepth 32768 in\n)?private theorem v(\d+)\b/gm)];
 const defs=new Map(matches.map((m,i)=>[+m[1],body.slice(m.index,i+1<matches.length?matches[i+1].index:tail).trim()]));
 const required=new Set(),needs=new Set();
 function add(i){if(required.has(i))return;const t=defs.get(i);if(!t)throw Error("missing proof "+i);required.add(i);
   for(const m of t.matchAll(/\bv(\d+)\b/g)){const ch=+m[1];if(ch!==i){if(ch>=i)throw Error("forward edge");add(ch);}}
   for(const m of t.matchAll(/\bs(\d+)\b/g))needs.add(+m[1]);
 }add(28);if(needs.has(27)||required.has(27))throw Error("prime47 dependency");
 const sorted=s=>[...s].sort((a,b)=>a-b);const closure=sorted(required),stateIds=sorted(needs);
 const prefix=body.slice(0,idx)+stateIds.map(n=>states.get(n)).join("\n")+"\n\n"+closure.map(n=>defs.get(n)).join("\n\n")+"\n\n";
 const theorem=priorChild.match(/^theorem OMA\.solution : [^\n]+ := by$/m)[0];
 const source=head+prefix+
 "theorem closed_45_61 : Derives 45 61 2 33554432 {13,19,43,61} := by\n"+
 "  have h := v28\n"+
 "  change Derives 45 61 2 33554432 ([13,19,43,61] : List ℕ).toFinset at h\n"+
 "  have e : ([13,19,43,61] : List ℕ).toFinset = ({13,19,43,61} : Finset ℕ) := by decide\n"+
 "  exact e ▸ h\n\n"+moduleEnd+"\n\n"+theorem+"\n"+
 "  change MathFleet.W114.HasWitness 45 61 2 33554432 {13,19,43,61}\n"+
 "  exact MathFleet.W114.derives_hasWitness MathFleet.W114.SmallForest.closed_45_61\n";
 if(/\b(?:sorry|admit|native_decide|powMod|w47BloomA|w47BloomB)\b/.test(source))throw Error("forbidden or retired declaration");
 if(source.match(/^def (?:p|cut)\d+ := (?:cut |packetCut )/gm)?.length!==171)throw Error("missing typed zero group");
 return {source,closure,states:stateIds};
}
function checkPrime61(load, candidate) {
 const file=load("fullscope-0"),counter={calls:0,small:0,proper_divisor:0,retained:0,non_small_distinct:0};
 const mod=(source,extras={})=>{const mod={exports:{}};new Function("module","require",...Object.keys(extras),source.replace(/^#![^\n]*\n/,""))(mod,k=>{if(k==="node:fs")return {};throw Error(k);},...Object.values(extras));return mod.exports;};
 const list=(s,name)=>s.split("private def "+name+" : Array ℕ := #[")[1].split("]")[0].split(",").map(v=>v.trim()).filter(Boolean).map(BigInt);
 const offsets=list(candidate,"prime61Offsets"),ds=list(candidate,"prime61Factors");
 const divisor=candidate.match(/private def prime61Divisor[\s\S]*?w47Residual/)[0],m=BigInt(divisor.match(/Offsets\[q % (\d+)\]/)[1]),len=BigInt(divisor.match(/offset\) % (\d+)\]/)[1]);
 if(BigInt(offsets.length)!==m||BigInt(ds.length)!==len)throw Error("source table sizes");
 const orig=load("cloud-profile-verify_847.cjs"),base=mod(orig).arithmetic(file),seen=new Map();
 function probe(q){counter.calls++;let row=seen.get(q);if(!row){let next=q>13n&&[3n,5n,7n,11n,13n].some(p=>q%p===0n),phase="small";
   if(!next){const d=ds[Number((q/m+offsets[Number(q%m)])%len)];next=1n<d&&d<q&&q%d===0n;phase=next?"proper_divisor":"retained";counter.non_small_distinct++;}
   if(base.comp(q)!==next)throw Error("candidate disagrees with the original at "+q);row=[next,phase];seen.set(q,row);}
   counter[row[1]]++;return row[0];}
 const ar=mod(orig.replace("  function comp(q) {","  function previousComp(q) {").replace("  const min=","  const comp=probe;\n  const min="),{probe}).arithmetic(file);
 const num=mod(load("fullscope-1")).canonicalNumerics(probe);
 function positive(st,row,xs,prices){
   const z=BigInt(row.z),H=BigInt(row.H),M=BigInt(row.scale),D=BigInt(st.D),lo=(BigInt(st.b)+1n<z?BigInt(st.b)+1n:z),lim=H>z-1n?H:z-1n;
   let children=[];
   const g=(i,p,a,used,omitted)=>{
     if(i<xs.length){g(i+1,p,a,used,[...omitted,xs[i]]);if(p*xs[i]<=lim+1n)g(i+1,p*xs[i],a+prices[i+1],true,omitted);return;}
     for(let j=0;j<=st.c+1;j++){
       let v=2n*3n**BigInt(j)*p,q=v-1n;
       if(j>=1&&lo<=q&&q<=lim&&q%2097152n===1n&&!probe(q))throw Error("positive congruence");
       if(j>st.c) continue;const charge=BigInt(j)*prices[0]+a;
       for(let k=1;v<=lim+1n;k++,v*=2n){
         q=v-1n;
         if((j||used)&&q<=H&&2n*M>charge*(q-1n)&&q>=z&&!probe(q))throw Error("positive price");
         if(BigInt(st.b)<q&&q<z&&q!==23n&&q!==137n&&q!==547n&&!probe(q))
           children.push([q,st.c-j,D*(1n<<BigInt(k)),[q,...omitted].sort((a,b)=>a<b?-1:a>b?1:0)]);
       }
     }
   };g(0,1n,0n,false,[]);return children.sort((a,b)=>a[0]<b[0]?-1:a[0]>b[0]?1:0);
 }


{
 const core=candidate.split("namespace MathFleet.W114.ZeroThree.Branch61Compact")[1].split("end MathFleet.W114.ZeroThree.Branch61Compact")[0];
 const dict=list(core,"factors"), l=(xs)=>xs.split(",").filter(Boolean).map(BigInt);
 const cutoffs=l(core.match(/private def cutoffs[^\n]+#\[([^\n]*?)\]/)[1]);
 const explicit=[...core.match(/private def explicitPrices[^\n]+#(\[\[[^\n]*\]\])/)[1].matchAll(/\[([0-9,]+)\]/g)].map(v=>l(v[1]));
 const text=load("whole61-0");const helper=text.slice(text.indexOf("const minimum"),text.indexOf("export function readCertificates")).replace("export function","function");
 const recover=new Function(helper+";return recoverPrices;")();
 const visited=new Map(), stat={groups:0,nodes:0,priced:0,terminal:0,edges:0,links:0,largest:0};
 const key=(lv,b,D,xs)=>[lv,b,D,...xs].join("/");
 const outerRows=core.split("\n").filter(v=>/^def (?:p|cut)\d+ := (?:cut |packetCut )/.test(v));
 for(const line of outerRows){
   const m=line.match(/^def (\w+) := (cut|packetCut) (\S+) (\S+) \[(.*?)\]$/);if(!m)throw Error("outer declaration");
   const [name,ctor,arg,c]=m.slice(1),ids=Array.from(m[5].matchAll(/A (\w+)/g),v=>v[1]);
   let s;if(ctor==="cut"){const code=BigInt(arg);let p=code/16384n;const xs=[];while(p){const i=p%128n;if(!i||i>BigInt(dict.length))throw Error("invalid factor");xs.push(dict[Number(i)-1]);p/=128n;}if(xs.length>9)throw Error("factor fuel");s=[Number(code%64n),xs.reduce((a,b)=>a>b?a:b,0n),1n<<(code/64n%256n),xs];}
   else{const f=arg.match(/^\((\d+),(\d+),(\d+),\[([\d,]+)\]\)$/);if(!f)throw Error("literal state");s=[Number(f[1]),BigInt(f[2]),BigInt(f[3]),l(f[4])];}
   const cut=new Set(ids.map(id=>{if(!visited.has(id))throw Error("forward edge");return visited.get(id)})); const used=new Set();let cursor=BigInt(c),here=0;
   function walk(level,b,D,xs){
     const k=key(level,b,D,xs);if(cut.has(k)){used.add(k);stat.links++;return}here++;stat.nodes++;
     const twice=6n*xs.reduce((a,b)=>a*b,1n);
     if(level<=0)throw Error("invalid zero level");
     if(D>=twice){stat.terminal++;return;}
     const flags=cursor%2048n;cursor/=2048n;const code=Number(flags%256n),mode=Number(flags/256n%4n),z=code?cutoffs[code-1]:b+1n;
     const gap=twice-D,ceil=(a,b)=>(a+b-1n)/b,maximum=(a,b)=>a>b?a:b;
     const H=maximum(1024n,maximum(4n*(b+1n),ceil(128n*BigInt(xs.length+1)*twice,gap)))*(flags<1024n?1n:16n);
     const M=1n<<BigInt(23+ceil(twice,gap).toString(2).length);
     const prices=mode===3?explicit[Number(cursor%64n)]:recover(xs,z,H,M,mode,probe);
     if(mode===3)cursor/=64n;const err=ar.price(b,D,xs,z,H,M,prices);if(err)throw Error("outer "+err+" "+k);stat.priced++;
     const ch=ar.successor(b,D,xs,z);stat.edges+=ch.length;for(const child of ch)walk(level-1,...child);
   }
   walk(...s);if(cursor!==0n||cut.size!==used.size)throw Error("outer cursor/cut");stat.largest=Math.max(stat.largest,here);visited.set(name,key(...s));stat.groups++;
 }
 if(stat.groups!==171||stat.nodes!==3063||stat.priced!==2351||stat.edges!==3059||stat.largest!==24)throw Error("incomplete outer61");
 const small=candidate.split("namespace MathFleet.W114.SmallForest")[1].split("end MathFleet.W114.SmallForest")[0];
 const states=new Map(Array.from(small.matchAll(/private def s(\d+) : Child := \((\d+),(\d+),(\d+),\[([\d,]+)\]\)/g),g=>[Number(g[1]),[BigInt(g[2]),Number(g[3]),BigInt(g[4]),l(g[5])]]));
 let smallRows=0,smallEdges=0;
 for(const m of small.matchAll(/finish s(\d+) ⟨(\d+),(\d+),(\d+),(\d+),(\d+),\[([\d,]+)\]⟩ \[([^\]]*)\]/g)){
   const id=Number(m[1]),[b,c,D,xs]=states.get(id),[z,H,e,M,r]=m.slice(2,7).map(BigInt),costs=l(m[7]);
   const old={z,H,e,scale:M},st={c,D,b},prices=[r,...costs],twice=2n*3n**BigInt(c+1)*xs.reduce((a,f)=>a*f,1n);
   if(z<44n||H<2n||M<=0n||D>twice||xs.length!==costs.length||new Set(xs).size!==xs.length||!prices.every(n=>2n*M<=n*(H-1n))||!num.budget(c,D,twice/2n,z,H,M,prices))throw Error("SmallForest scalar "+id);
   if(Number(e)!==[7,13,17,19,31,61,89].find(v=>(1n<<BigInt(v))-1n>=z))throw Error("wrong exponent");
   const kids=positive(st,old,xs,prices),wants=[...m[8].matchAll(/s(\d+)/g)].map(n=>states.get(Number(n[1])));
   const serialize=t=>t.map(v=>Array.isArray(v)?v.join(","):String(v)).join("/");
   if(kids.map(serialize).join(";")!==wants.map(serialize).join(";"))throw Error("SmallForest successor "+id);smallRows++;smallEdges+=kids.length;
 }
 if(smallRows!==17||states.size!==21)throw Error("incomplete SmallForest "+smallRows);
 return {prime61:stat,small_forest:{rows:smallRows,edges:smallEdges},calls:counter.calls,completed:counter,arithmetic:ar.metrics};
}

}
const tsv=fs.readFileSync(path.join(__dirname,"outer-query-factors.tsv"));
if(sha(tsv)!=="523df678bea0be9854c08016007064ce73309fa8b0648cc3dc8abe533d1838a9")throw Error("changed divisor census");
const keys=Object.create(null),factors=[];
for(const line of tsv.toString("utf8").trim().split("\n").slice(1)){
  const [q,n,positive,d]=line.split("\t");keys[q]=2*Number(n)+Number(positive);if(positive==="1")factors.push([q,d]);
}
const table=makeOuterTable(keys,factors),built=render61(load("fullscope-0"),load("prior-child"),table),source=built.source;
if(Buffer.byteLength(source)!==144048||sha(source)!=="b78183e1817d0943912cf2ad532e1005a85e429323ddac29ac1297a39d92bea4")throw Error("exact registered child differs");
const verified=checkPrime61(load,source);
fs.writeFileSync(output,source);fs.writeFileSync(receipt,JSON.stringify(verified,null,2)+"\n");
