"use strict";
const fs=require("node:fs"),crypto=require("node:crypto");
function tree(gs){const t={g:[],kids:{},ids:[]};for(let i=0;i<gs.length;i++){let x=t;x.ids.push(i);for(const l of gs[i]){x=x.kids[l]??=( {g:x.g.concat(l),kids:{},ids:[]} );x.ids.push(i)}if(x.leaf!==undefined)throw Error('duplicate');x.leaf=i}return t}
function maximal(t,ids){const s=new Set(ids),o=[];function walk(x){if(x.ids.every(i=>s.has(i))){o.push(x);return}for(const y of Object.values(x.kids))walk(y)}walk(t);return o.sort((a,b)=>a.ids[0]-b.ids[0])}
function makeOpenProof(G,prior,current){const t=tree(G),priorM=maximal(t,prior),S=new Set(current),old=new Set(prior),newIds=current.filter(i=>!old.has(i)),rest=G.map((_,j)=>j).filter(i=>!S.has(i)),sources=priorM.map(x=>x.g).concat(newIds.map(i=>G[i]),rest.map(i=>G[i])),idx=new Map(sources.map((g,i)=>[g.join(','),i]));const leaves=[],nodes=[];function cut(x){const hit=idx.get(x.g.join(','));if(hit!==undefined){leaves.push(hit);return'.leaf '+hit}const a=Object.keys(x.kids).map(Number);if(a.length!==2||a[0]!==-a[1])throw Error('not the genuine positive/negative split');const v=Math.abs(a[0]);nodes.push(v);return'.split '+v+' ('+cut(x.kids[v])+') ('+cut(x.kids[-v])+')'}const proof=cut(t),check=sources.length===leaves.length&&nodes.length+1===leaves.length&&new Set(leaves).size===sources.length;if(!check)throw Error('source cover not exact');const cube=g=>'['+g.slice().reverse().map(v=>(v>0?'r ':'b ')+Math.abs(v)).join(', ')+']';const s=`import CoverageCore

/-! An exhaustive binary partition of all Boolean assignments into the previously recovered source premises and the 163 outstanding historical Green-17 guards. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace W117Residual163
open W117Coverage
private def r (i : Nat) : Nat × Bool := (i,true)
private def b (i : Nat) : Nat × Bool := (i,false)

def recovered : List Cube := [
${sources.slice(0,-rest.length).map(cube).join(',\n')}]

def outstanding : List (Nat × Cube) := [
${rest.map(i=>'('+i+', '+cube(G[i])+')').join(',\n')}]

def sources : List Cube := recovered ++ outstanding.map Prod.snd
def partition : Tree := ${proof}

theorem verified : verify sources partition [] = true := by decide
theorem coveredComponents : recovered.length = ${sources.length-rest.length} := by decide
theorem remainingCount : outstanding.length = ${rest.length} := by decide
theorem fieldCount : sources.length = ${sources.length} := by decide

theorem no_assignment (f : Nat → Bool)
    (hs : ∀ i c, sources[i]? = some c → ¬ Holds f c) : False :=
  verify_sound f sources hs partition [] verified True.intro

#print axioms verified
#print axioms no_assignment
end W117Residual163
`;return{lean:s,src:sources,outstanding:rest,prior:priorM.length,added:newIds.length,nodes:nodes.length}}
const [roster,old,next]=process.argv.slice(2),bytes=fs.readFileSync(roster);
if(crypto.createHash("sha256").update(bytes).digest("hex")!=="31ddc2388f82da684bd318eb6a72f0dea6234ed5b0713b3db427735db9c6a612")throw Error("historical roster changed");
const result=makeOpenProof(JSON.parse(bytes),JSON.parse(fs.readFileSync(old)).ids,JSON.parse(fs.readFileSync(next)).ids);
if(result.prior!==109||result.added!==52||result.outstanding.length!==163||result.nodes!==323)throw Error("coverage changed");
process.stdout.write(result.lean);
