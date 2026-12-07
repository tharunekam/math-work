"use strict";
const fs = require("node:fs");
const crypto = require("node:crypto");
function tree(gs){const t={g:[],kids:{},ids:[]};for(let i=0;i<gs.length;i++){let x=t;x.ids.push(i);for(const l of gs[i]){x=x.kids[l]??=( {g:x.g.concat(l),kids:{},ids:[]} );x.ids.push(i)}if(x.leaf!==undefined)throw Error('duplicate');x.leaf=i}return t}
function maximal(t,ids){const s=new Set(ids),o=[];function walk(x){if(x.ids.every(i=>s.has(i))){o.push(x);return}for(const y of Object.values(x.kids))walk(y)}walk(t);return o.sort((a,b)=>a.ids[0]-b.ids[0])}
function emitCoverage(G,prior,later){const tr=tree(G),A=maximal(tr,prior),B=maximal(tr,later),before=new Set(prior),add=later.filter(v=>!before.has(v)),src=[...A.map(x=>x.g),...add.map(j=>G[j])],idx=new Map(src.map((v,k)=>[v.join(','),k]));let splits=0,leaves=0;const full=[];function witness(x){const a=idx.get(x.g.join(','));if(a!==undefined){leaves++;return'.leaf '+a}const ks=Object.keys(x.kids).map(Number);if(ks.length!==2||ks[0]!==-ks[1])throw Error('not a real fork');const w=Math.abs(ks[0]);splits++;return '.split '+w+' ('+witness(x.kids[w])+') ('+witness(x.kids[-w])+')'}function cube(a){return'['+a.map(v=>(v>0?'r ':'b ')+Math.abs(v)).join(', ')+']'}const groups=B.map(x=>{const v=x.g.slice().reverse(),t=witness(x),s=x.ids.map(i=>{if(!x.g.every((l,j)=>l===G[i][j]))throw Error('roster not a prefix');const a=G[i].slice(x.g.length).reverse();if([...a,...v].reverse().join(',')!==G[i].join(','))throw Error('signed guard mismatch');full.push(i);return'('+i+', '+cube(a)+')'});return'  ⟨'+cube(v)+', '+t+', ['+s.join(',\n    ')+']⟩'});if(full.join(',')!==later.join(',')||leaves!==src.length||splits!==src.length-B.length)throw Error('coverage mismatch');const lean=`import CoverageCore

/-! Exact conditional composition over the ${later.length} recovered historical guards. Each entry's full signed cube is its reversed suffix followed by its group's reversed prefix. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace W117Coverage${later.length}
open W117Coverage
private def r (x : Nat) : Nat × Bool := (x,true)
private def b (x : Nat) : Nat × Bool := (x,false)

def sources : List Cube := [
${src.map(x=>'  '+cube(x.slice().reverse())).join(',\n')}]

def groups : List Group := [
${groups.join(',\n')}]

theorem verified : verifyGroups sources groups = true := by decide
def coveredIds : List Nat := groups.flatMap fun g => g.entries.map Prod.fst
theorem exactCount : coveredIds.length = ${later.length} := by decide
theorem sortedIds : increasing coveredIds = true := by decide
theorem sourceCount : sources.length = ${src.length} := by decide
theorem maximalCount : groups.length = ${B.length} := by decide

theorem covered (f : Nat → Bool) (hs : ∀ i c, sources[i]? = some c → ¬ Holds f c) :
    ∀ g ∈ groups, ∀ e ∈ g.entries, ¬ Holds f (e.2 ++ g.signedPrefix) := by
  intro g hg e _ hm
  exact groups_sound f sources hs groups verified g hg (holds_tail f e.2 g.signedPrefix hm)

#print axioms verified
#print axioms exactCount
#print axioms sortedIds
#print axioms covered
end W117Coverage${later.length}
`;return{lean,summary:{originals:later.length,prior:prior.length,priorMaximal:A.length,newSigned:add.length,assumptions:src.length,groups:B.length,splitCount:splits,nativeCaseCoverage:true,externallyOrdinary:false},inputs:src,groupCount:B.length}}
const [rosterPath, earlierPath, nextPath] = process.argv.slice(2);
const raw = fs.readFileSync(rosterPath);
const digest = crypto.createHash("sha256").update(raw).digest("hex");
if (digest !== "31ddc2388f82da684bd318eb6a72f0dea6234ed5b0713b3db427735db9c6a612") throw Error("changed original signed roster");
const earlier = JSON.parse(fs.readFileSync(earlierPath, "utf8"));
const next = JSON.parse(fs.readFileSync(nextPath, "utf8"));
if (earlier.count !== 1976 || next.count !== 2028 || !earlier.ids.every(x => next.ids.includes(x))) throw Error("invalid source coverage");
const result = emitCoverage(JSON.parse(raw), earlier.ids, next.ids);
process.stderr.write(JSON.stringify(result.summary) + "\n");
process.stdout.write(result.lean);
