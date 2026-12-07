"use strict";
const fs = require("node:fs"), path = require("node:path"), crypto = require("node:crypto");
const sha = s => crypto.createHash("sha256").update(s).digest("hex");
function makeOptionalRedGate(base) {
 const first=base.indexOf("private def spreadStages "),last=base.indexOf("private def compactBoard ",first);if(first<0||last<=first)throw Error("Missing rank map");const spread=base.slice(first,last);let s=base.slice(0,first)+base.slice(last);
 const fields=((1n<<(4n*218n))-1n)/15n, windows=Array.from({length:15},(_,i)=>{const d=BigInt(i+1),sh=4n*d,pat=((1n<<(15n*sh))-1n)/((1n<<sh)-1n),valid=fields&((1n<<(4n*(218n-14n*d)))-1n);return `    (${i}, 0x${pat.toString(16)}, ${14n*sh}, 0x${valid.toString(16)})`});
 const functions=`private abbrev NearWindow := Fin 15 × Nat × Nat × Nat

private def nearWindows : List NearWindow := [
${windows.join(",\n")}]

private def canForceRed (r4 b4 : Nat) (w : NearWindow) : Bool :=
  let red := (r4 * w.2.1) >>> w.2.2.1
  let blue := (b4 * w.2.1) >>> w.2.2.1
  let blocked := red ||| (red >>> 1) ||| (red >>> 2) ||| (red >>> 3)
  let starts := w.2.2.2 &&& (blue >>> 1) &&& (blue >>> 2) &&& (blue >>> 3)
  (starts ^^^ (starts &&& blocked)) != 0

private def chooseRed (m b : Nat) (use : NearWindow → Bool) : List NearWindow → Nat → Nat
  | [], acc => acc
  | w :: ws, acc =>
    if (acc &&& b) != 0 then acc
    else chooseRed m b use ws (if use w then acc ||| force15 m (w.1.val+1) b else acc)

private theorem chooseRed_ok {c : Nat → Bool} (hn : ¬ Goal 218 c) {b : Nat}
    (hmb : Masked 218 0 b) (fb : Fact 218 c false 0 b) (use : NearWindow → Bool) :
    ∀ (ws : List NearWindow) (acc : Nat), Fact 218 c true 0 acc →
      Fact 218 c true 0 (chooseRed (low 218) b use ws acc)
  | [], _, ha => ha
  | w :: ws, acc, ha => by
    simp only [chooseRed]
    split
    · exact ha
    · apply chooseRed_ok hn hmb fb use ws
      split
      · exact fact_or ha (force15_sound (g := 0) (by decide) (by decide) hn
          (Nat.zero_lt_succ _) w.1.isLt hmb fb)
      · exact ha

private def filteredReds (m r b : Nat) : Nat :=
  let stages := spreadStages 4
  chooseRed m b (canForceRed (spreadBoard stages r) (spreadBoard stages b)) nearWindows r

`;const spot=s.indexOf("private def sparseStep");if(spot<0)throw Error("No blue step");s=s.slice(0,spot)+spread+functions+s.slice(spot);const old="gatherAcc (fun d => force15 m d b) 15 s.1";const tmp=s.slice(s.indexOf("private def sparseStep"),s.indexOf("private def cutRounds"));const rep=tmp.replaceAll(old,"filteredReds m s.1 b").replace("fact_and_left <| gatherAcc_fact 15 s.1\n      (fun d h1 h2 => force15_sound (g := 0) (by decide) (by decide) hn h1 h2 hmb fb') fr","fact_and_left (chooseRed_ok hn hmb fb' _ nearWindows s.1 fr)");if(rep===tmp||rep.includes("gatherAcc_fact"))throw Error("Red force proof did not change");s=s.replace(tmp,rep);return {source:s,proof:functions,spread};
}
function natTapes(source){
 const off=source.indexOf("private def tapeDigit "),end=source.indexOf("private def inferredTree ",off);if(off<0||end<off)throw Error("Missing decoder");
 let s=source.slice(0,off)+source.slice(end);s=s.replace("private theorem ck (k : Nat) (code : String)","private theorem ck (k code : Nat)").replace("(inferredTree k (shapeCode code) s)","(inferredTree k code s)");const alpha="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";let count=0;s=s.replace(/ck (\d+) "([A-Za-z0-9+/]+)"/g,(all,k,v)=>{let n=0n;for(const c of v)n=(n<<6n)+BigInt(alpha.indexOf(c));count++;return "ck "+k+" 0x"+n.toString(16)});if(count!==1110||s.includes("shapeCode")||s.includes("tapeDigit"))throw Error("Unused original decoder");return s;}
function compactPaths(source){
 const follow=`private def follow : Nat → (Nat × Nat) → Nat → (Nat × Nat)
  | 0, s, _ => s
  | k+1, s, code =>
    if code = 1 then s
    else
      let bit := 1 <<< (code &&& 255)
      let t := if code.testBit 8 then (s.1 ||| bit, s.2) else (s.1, s.2 ||| bit)
      follow k t (code >>> 9)

`;
 let n=source.indexOf("namespace P1\n");if(n<0)throw Error("No case declarations");let s=source.slice(0,n)+follow+source.slice(n);
 let receipts=[];
 for(const ci of [1,2,3,4]){
   const begin=s.indexOf("namespace P"+ci+"\n"),end=s.indexOf("\nend P"+ci,begin);if(begin<0||end<0)throw Error("No original case "+ci);
   const str=s.slice(begin,end);const groups=[...str.matchAll(/^private theorem closed(\d+) : ClosedState 218 \(red\1, blue\1\) :=\n([^\n]+)\n/gm)];if(!groups.length)throw Error("No original split tree");let cur=str;
   for(const [_,profile,term]of groups){
    const get=(lab)=>{const m=new RegExp("def "+lab+profile+" : Nat := (0x[0-9a-f]+)").exec(str);if(!m)throw Error("Missing initial seed");return BigInt(m[1]);};
    const rbase=get("red"),bbase=get("blue"),ts=term.match(/\(|\)|br|\d+|s\d+_\d+/g),dst={},paths=[];let k=0;
    function expr(r,b,steps){const v=ts[k++];if(v==="("){if(ts[k++]!=="br")throw Error("Unknown original split");const p=Number(ts[k++]);if(!Number.isInteger(p)||p<0||p>=218)throw Error("Bad source split");const bit=1n<<BigInt(p);expr(r|bit,b,[...steps,p+256]);expr(r,b|bit,[...steps,p]);if(ts[k++]!==")")throw Error("Unclosed tree");}else {if(!new RegExp("^s"+profile+"_\\d+$").test(v)||dst[v])throw Error("Bad original root "+v);let z=1n;for(const u of steps.slice().reverse())z=(z<<9n)+BigInt(u);dst[v]={r,b,z};paths.push(steps.length);}}
    expr(rbase,bbase,[]);if(k!==ts.length)throw Error("Unused original tree terms");
    const max=Math.max(...paths),re=new RegExp("^lemma (s"+profile+"_\\d+) : C \\((0x[0-9a-f]+),(0x[0-9a-f]+)\\) :=", "gm");let m=0;
    cur=cur.replace(re,(_,name,rb,bb)=>{const row=dst[name];if(!row||row.r!==BigInt(rb)||row.b!==BigInt(bb))throw Error("Original concrete mask mismatch "+name);let r=rbase,b=bbase,code=row.z,depth=0;for(;depth<max&&code!==1n;depth++,code>>=9n){const bit=1n<<(code&255n);if(code&256n)r|=bit;else b|=bit;}if(r!==row.r||b!==row.b||code!==1n)throw Error("Compact path replay failed");m++;return"lemma "+name+" : T"+profile+" 0x"+row.z.toString(16)+" :=";});
    if(m!==paths.length)throw Error("Number of original masks changed");const first=cur.indexOf("lemma s"+profile+"_0 : T"+profile+" ");const sec=cur.lastIndexOf("set_option maxHeartbeats 0 in\nset_option maxRecDepth 100000 in\n",first);if(first<0||sec<0)throw Error("Unbound certificate section");const ab=`private abbrev T${profile} (z : Nat) := C (follow ${max} (red${profile}, blue${profile}) z)\n\n`;cur=cur.slice(0,sec)+ab+cur.slice(sec);receipts.push([ci,Number(profile),m,max,paths.reduce((x,y)=>x+y,0)]);}
   s=s.slice(0,begin)+cur+s.slice(end);}
 return{s,receipts};
}
function trimUnusedCore(source){const n0=source.indexOf("namespace OMA.W315FirstRed"),n1=source.indexOf("namespace P1",n0);if(n0<0||n1<n0)throw Error("No original core namespace");const from=source.indexOf("\n",n0)+1,inner=source.slice(from,n1),end=source.slice(n1);const entries=[...inner.matchAll(/^(@\[simp\] )?(?:private |protected )?(?:def|abbrev|lemma|theorem) ([A-Za-z_][\w']*)(?=\s|[:{(])/gm)];if(!entries.length||/\b(?:attribute|macro|syntax|instance|export)\b/.test(inner)||inner.split("@[").length-1!==entries.filter(m=>m[1]).length)throw Error("Unknown original declaration or attribute");const nodes=new Map();for(let i=0;i<entries.length;i++){const m=entries[i],node=m[2],body=inner.slice(m.index,entries[i+1]?.index??inner.length);if(nodes.has(node))throw Error("Duplicate "+node);nodes.set(node,{body,simp:!!m[1],re:new RegExp("(^|[^A-Za-z0-9_'])"+node+"(?=[^A-Za-z0-9_']|$)")});}const kept=new Set();for(const [n,q]of nodes)if(q.simp||q.re.test(end))kept.add(n);const roots=[...kept];let changed=true;while(changed){changed=false;for(const n of [...kept])for(const [m,q]of nodes)if(!kept.has(m)&&q.re.test(nodes.get(n).body)){kept.add(m);changed=true;}}let out=source.slice(0,from)+inner.slice(0,entries[0].index);for(const [n,q]of nodes)if(kept.has(n))out+=q.body;out+=end;return{s:out,deleted:[...nodes.keys()].filter(k=>!kept.has(k)),roots,kept:kept.size};}
function pairConcreteProofs(s) {
 const opts="set_option maxHeartbeats 0 in\nset_option maxRecDepth 100000 in\n";let n=0,pairs=0,singles=0;const profiles=[];
 for(const ci of [1,2,3,4]){
  const a=s.indexOf("namespace P"+ci+"\n"),b=s.indexOf("\nend P"+ci,a);if(a<0||b<a)throw Error("Missing case");let t=s.slice(a,b);const regex=new RegExp(opts+"lemma (s(\\d+)_(\\d+)) : (T\\2 0x[0-9a-f]+) :=\\n  (ck \\d+ 0x[0-9a-f]+)\\n","g");const arr=[...t.matchAll(regex)],groups=new Map();for(const row of arr){const g=groups.get(row[2])||[];g.push(row);groups.set(row[2],g);}let total=0;
  for(const [p,rs]of groups){const mapping=new Map(),pack=[];for(let i=0;i<rs.length;i+=2){const u=rs[i],v=rs[i+1];if(u[3]!==String(i)||v&&v[3]!==String(i+1))throw Error("Wrong original pair order");
   if(!v){pack.push(u[0]);singles++;continue;}const name="q"+p+"_"+(i/2);pack.push(opts+"private theorem "+name+" : "+u[4]+" ∧ "+v[4]+" :=\n  ⟨"+u[5]+", "+v[5]+"⟩\n");mapping.set(u[1],name+".1");mapping.set(v[1],name+".2");pairs++;}
   const start=t.indexOf(rs[0][0]),finish=t.indexOf(rs.at(-1)[0])+rs.at(-1)[0].length;const original=t.slice(start,finish),expected=rs.map(x=>x[0]).join("\n");if(original!==expected)throw Error("A non-guard declaration falls within "+ci+"/"+p);
   const rest=t.slice(finish);const originalJoin=new RegExp("private theorem closed"+p+" :[^\\n]*\\n([^\\n]+)").exec(rest);if(!originalJoin)throw Error("Missing original case join");const tokens=[...originalJoin[1].matchAll(/\bs\d+_\d+\b/g)].map(x=>x[0]);if(tokens.length!==rs.length||new Set(tokens).size!==rs.length||!rs.every(x=>tokens.includes(x[1])))throw Error("Original branch references");
   const term=originalJoin[1].replace(/\bs\d+_\d+\b/g,k=>mapping.get(k)||k);t=t.slice(0,start)+pack.join("\n")+rest.replace(originalJoin[1],term);n+=rs.length;total+=rs.length;profiles.push([ci,+p,rs.length,Math.floor(rs.length/2)]);
  }
  if(!total)throw Error("Empty case");s=s.slice(0,a)+t+s.slice(b);
 }
 if(n!==1110||2*pairs+singles!==n||profiles.length!==15)throw Error("Not all actual proof values paired");return {s,profiles,pairs,singles};
}
const raw = fs.readFileSync(process.argv[2], "utf8"), out = process.argv[3];
if (sha(raw) !== "f62a320440756d2c706d06ad090651201cd3f5d3b6c3b8b82626ee0063bbbded") throw Error("Wrong original sparse source");
const gate = makeOptionalRedGate(raw).source;
if (sha(gate) !== "41ee7a142c893d4a9f9e2a466b0e2173178460520b6624014873070f11547c51") throw Error("Wrong filtered recurrence");
const typed = compactPaths(natTapes(gate)), minimal = trimUnusedCore(typed.s), final = pairConcreteProofs(minimal.s).s;
if (sha(final) !== "498fbaead43f2ba485e86621de43719364d7c7cb9f30321e028be01bc5ca9df1" || Buffer.byteLength(final) > 524288) throw Error("Wrong exact complete source");
fs.mkdirSync(out, {recursive:true});
fs.writeFileSync(path.join(out, "arithmetic-input.lean"), gate);
fs.writeFileSync(path.join(out, "Green14.W_3_15.R1.H2.R1.H3.R1.H1.R1.H2.R1.H4.lean"), final);
