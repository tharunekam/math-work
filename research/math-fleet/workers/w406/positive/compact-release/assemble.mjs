import fs from 'node:fs';
function simplifyCutSources(source){
 let s=source;const before=s.indexOf("namespace MathFleet.W406.SplitFirstCut"),begin=s.indexOf("private def state0",before),end=s.indexOf("theorem firstCut_valid",begin);let original=s.slice(begin,end),rows=original.split(/(?=^private def state\d+ :)/m).filter(t=>t.trim());if(rows.length!==52)throw Error("expected 52 cuts");
 const cuts=["/-- Check a decoded zero subtree against its original packet and cursor. -/",
 "private def checkedCut (root : State) (prior : Nat) (start finish : Position) (children : List ZeroCut)",
 "    (ok : (runZero root children packet prior start).1 = true := by decide +kernel) : ZeroCut :=",
 "  ⟨⟨root, verifyZeroChunk root children packet prior start ok⟩, finish⟩",""];
 for(let i=0;i<rows.length;i++){
  const r=rows[i],m=r.match(/^private def state(\d+) : State := (.*)\nprivate def before\d+ : Position := (.*)\nprivate def previous\d+ : List ZeroCut := (.*)\nprivate theorem check\d+ :\n    \(runZero state\d+ previous\d+ packet (\d+) before\d+\)\.1 = true := by\n  decide \+kernel\nprivate def cut\d+ : ZeroCut :=\n  ⟨⟨state\d+, verifyZeroChunk state\d+ previous\d+ packet (\d+) before\d+ check\d+⟩, (⟨.*⟩)⟩/m);
  if(!m||+m[1]!==i||m[5]!==m[6])throw Error("unrecognized cut "+i);
  cuts.push(`private def cut${i} := checkedCut ${m[2]} ${m[5]}`,`  ${m[3]} ${m[7]} ${m[4]}`);
 }
 s=s.slice(0,begin)+cuts.join("\n")+"\n\n"+s.slice(end);
 const reg=/private theorem compute \{b : Bool\}[\s\S]*? : b = true := h/;
 if(!reg.test(s))throw Error("missing original compute tactic");
 const auto="by\n      set_option maxRecDepth 32768 in\n        set_option maxHeartbeats 10000000 in decide +kernel";
 const old=s.slice(s.indexOf("namespace MathFleet.W114.Branch47Upper"));
 const changed=old.replace(reg,`/-- Reassemble a zero cut after the kernel verifies its full subtree. -/
private def verifiedZero (i : Nat) (cuts : List ZeroCut)
    (h : (z i cuts).ok := ${auto}) : ZeroCut :=
  (z i cuts).cut h

/-- Reassemble a mixed cut after the same check with its positive children. -/
private def verifiedMixed (i : Nat) (zeros : List ZeroCut) (positives : List PositiveCut)
    (h : (m i zeros positives).ok := ${auto}) : PositiveCut :=
  (m i zeros positives).cut h`);
 let count=0;
 let replaced=changed.replace(/^private def v(\d+) := ([zm]) (\d+) (.*)\nprivate theorem h(\d+) : v(\d+)\.ok := compute$/gm,(all,i,type,j,children,k,l)=>{if(i!==j||j!==k||k!==l)throw Error("mismatched proof node");count++;return `private def checked${i} := ${type==="z"?"verifiedZero":"verifiedMixed"} ${i} ${children}`}).replace(/\bv(\d+)\.cut h(\d+)\b/g,(all,a,b)=>{if(a!==b)throw Error("mismatched edge");return "checked"+a;});
 if(count!==478)throw Error("expected 478 postorder checks; got "+count);
 return s.slice(0,s.indexOf("namespace MathFleet.W114.Branch47Upper"))+replaced;
}
function inlineCutGroups(source, stride=24){
  const marks=new Map(),counts=new Map(),lines=source.split("\n");const rx=/^private def checked(\d+) := (verified(?:Zero|Mixed) .*)$/;
  for(const line of lines){let m=line.match(rx);if(m){const n=+m[1];marks.set(n,m[2]);for(const ref of m[2].matchAll(/\bchecked(\d+)\b/g)){let j=+ref[1];counts.set(j,(counts.get(j)??0)+1)}}}
  if(marks.size!==478||Array.from(marks.keys()).some(i=>i!==478&&counts.get(i)!==1))throw Error("cuts must form a tree");
  const depth=new Map(),cache=new Map();
  for(const [i,rhs] of marks){let d=1;for(const m of rhs.matchAll(/\bchecked(\d+)\b/g))d=Math.max(d,1+(depth.get(+m[1])??0));depth.set(i,d%stride)}
  const declared=new Set([...marks.keys()].filter(i=>depth.get(i)===0||i===478));
  function expression(i){if(cache.has(i))return cache.get(i);let rhs=marks.get(i).replace(/\bchecked(\d+)\b/g,(m,n)=>declared.has(+n)?m:expression(+n));cache.set(i,rhs);return rhs;}
  return {retained:declared.size,source:lines.flatMap(l=>{const m=l.match(rx);if(!m)return[l];const i=+m[1];return declared.has(i)?[`private def checked${i} := ${expression(i)}`]:[]}).join("\n")};
}
function formatCompactCuts(source, stride=4){
  let q=inlineCutGroups(simplifyCutSources(source),stride);
  let s=q.source.replace(/\bverifiedZero\b/g,"zeroCut").replace(/\bverifiedMixed\b/g,"mixedCut");
  // Assign the same local recursion and heartbeat options once for each generated
  // section; they had been repeated before each individual numeric decision.
  for(const ns of ["MathFleet.W114.ZeroThree.Branch61Compact","MathFleet.W114.SmallForest"]){
    const start=s.indexOf("namespace "+ns+"\n"),end=s.indexOf("\nend "+ns,start);
    if(start<0||end<0)throw Error("missing numeric section "+ns);
    let part=s.slice(start,end),depth=part.match(/^set_option maxRecDepth 32768 in$/gm)?.length??0;
    let beats=part.match(/^set_option maxHeartbeats 10000000 in$/gm)?.length??0;
    if(!depth)continue;
    part=part.replace(/^set_option maxRecDepth 32768 in\n/gm,"").replace(/^set_option maxHeartbeats 10000000 in\n/gm,"");
    const opts="set_option maxRecDepth 32768\n"+(beats?"set_option maxHeartbeats 10000000\n":"");
    part=part.replace("namespace "+ns+"\n","namespace "+ns+"\n\n"+opts);
    s=s.slice(0,start)+part+s.slice(end);
  }
  let powers=0;s=s.replace(/(^private def cut\d+ := checkedCut \(\d+, \d+, )(\d+)(, \[)/gm,(whole,head,d,tail)=>{
    const n=BigInt(d);if(n<1048576n||(n&(n-1n)))return whole;powers++;return head+"2^"+(n.toString(2).length-1)+tail;});
  // Wrap the generated forest at term boundaries while preserving Lean's layout.
  const lines=s.split("\n").flatMap(l=>{
    if(!/^private def checked\d+ :=/.test(l)||l.length<110)return [l];
    let input=l.slice(l.indexOf(":=")+3),out=[l.slice(0,l.indexOf(":=")+2)];
    while(input.length>106){let p=input.lastIndexOf(",",101);if(p<12)p=input.indexOf(",",101);if(p<0)break;out.push("  "+input.slice(0,p+1));input=input.slice(p+1).trimStart();}
    if(input)out.push("  "+input);return out;
  });
  return {source:lines.join("\n"),retained:q.retained,powers};
}
const original = fs.readFileSync(process.argv[2], "utf8");
const before = "  · intro j U hu\n    dsimp only\n    intro hj hlo hhi hmod";
const after = "  · intro j U hu hj hlo hhi hmod";
if (original.split(before).length !== 2) throw Error("unexpected reflection residue lemma");
const {source} = formatCompactCuts(original.replace(before, after), 4);
const credit = "-- Credit: @tharunekam integrated and checked the finite certificate.\n-- TheBarLab supplied the registered reduction, Julian Ibarz the zero-three\n-- checker, and the W43, W36 and W114 contributors the numerical certificate.\n";
process.stdout.write(source.split("\n").map(x => x.trimEnd()).join("\n").replace("import Mathlib\n","import Mathlib\n\n"+credit));
