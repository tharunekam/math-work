// Run from any directory with Node.js 18+: node runs/chunk-audit/independent-audit.mjs
import {readFileSync} from "node:fs";
import {runInNewContext} from "node:vm";
const read = name => readFileSync(new URL(name, import.meta.url), "utf8");
const replay = read("../../tools/replay-1471.mjs");
const marker = replay.indexOf("let depthMaximum = 0;");
if (marker < 0) throw Error("unrecognized replay source");
const {root, childStates} = runInNewContext(replay.slice(0,marker)+"\n({root,childStates})");
const source = read("../../src/PrefixChunkedCandidate.lean");
const cuts = [];
const serial = s => [String(s.num),String(s.den),s.tops.join(","),String(s.last),String(s.spent)].join("|");
function walk(s, depth) {
  if (depth >= 96) throw Error("search fuel exhausted");
  let size=1, total=1;
  const frontier=[];
  for (const c of childStates(s)) {
    const t=walk(c,depth+1);
    size+=t.size; total+=t.total; frontier.push(...t.frontier);
  }
  if (size<800 && depth>0) return {size,total,frontier};
  const id=cuts.length;
  cuts.push({s,size,total,frontier});
  return {size:1,total,frontier:[id]};
}
const {total} = walk(root,0);
const rx=/private def p(\d+) : Certified :=\n  piece \((\d+),(\d+),\[([\d,]*)\],(\d+),(\d+)\) \[([p\d,]*)\] \(by decide \+kernel\)/g;
const decls=[...source.matchAll(rx)];
if (decls.length!==cuts.length) throw Error("missing pieces");
const gcd=(a,b)=>b?gcd(b,a%b):a;
const divide=(s,g)=>({...s,num:s.num/g,den:s.den/g});
let hits=0, visits=0;
const rawBits=[], reducedBits=[];
for (const [i,c] of cuts.entries()) {
  const m=decls[i], s=c.s;
  if (+m[1]!==i || m.slice(2,7).join("|")!==serial(s) || m[7]!==c.frontier.map(j=>"p"+j).join(",")) throw Error("source mismatch at "+i);
  const g=gcd(s.num,s.den), reduced=divide(s,g);
  const product=s.tops.reduce((a,b)=>a*b,1n);
  let u=reduced.num/(3n**BigInt(s.spent));
  if (reduced.den!==product || u*(3n**BigInt(s.spent))!==reduced.num || u<=0n || (u&(u-1n))!==0n) throw Error("prime normalization mismatch");
  rawBits.push(s.num.toString(2).length); reducedBits.push(reduced.num.toString(2).length);
  const fr=new Set(c.frontier.map(j=>serial(divide(cuts[j].s,g))));
  let count=0;
  function check(t,depth) {
    if (depth>=96) throw Error("normalized search fuel exhausted");
    count++;
    if (fr.delete(serial(t))) { hits++; return; }
    for (const v of childStates(t)) check(v,depth+1);
  }
  check(reduced,0);
  if (fr.size || count!==c.size) throw Error("normalized frontier mismatch at "+i);
  visits+=count;
}
if (visits!==total+hits || hits!==cuts.length-1) throw Error("tree count mismatch");
const quantiles=xs=>{xs.sort((a,b)=>a-b);return [xs[0],xs[(xs.length-1)>>1],xs.at(-1)];};
const sizes=cuts.map(e=>e.size);
console.log(JSON.stringify({precision:88,pieces:cuts.length,edges:hits,total,groundNodeVisits:visits,
 smallestPiece:Math.min(...sizes),largestPiece:Math.max(...sizes),sourceMismatches:0,
 normalizedMismatches:0,rawNumeratorBits:quantiles(rawBits),normalizedNumeratorBits:quantiles(reducedBits),
 rootGCD:String(gcd(root.num,root.den))},null,2));
