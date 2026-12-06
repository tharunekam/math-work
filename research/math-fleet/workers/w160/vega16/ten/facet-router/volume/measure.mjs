import {readFileSync} from "node:fs";
import {createHash} from "node:crypto";
import assert from "node:assert/strict";
const read = p => readFileSync(new URL(p,import.meta.url));
const sources = JSON.parse(read("./sources.json"));
const geom = JSON.parse(read("../bindings.json"));
function pin(file,wanted) {
  const data = read(file);
  assert.equal(data.length,wanted.bytes);
  assert.equal(createHash("sha256").update(data).digest("hex"),wanted.sha256);
  assert.equal(createHash("sha1").update("blob "+data.length+"\0").update(data).digest("hex"),wanted.git_blob);
  return data.toString("utf8");
}
function geometricVolumes(poly,tri,tree) {
  const V=poly.vertices.map(v=>v.map(BigInt));
  const F=poly.constraints.map(v=>v.map(BigInt));
  function gcd(a,b){while(b)[a,b]=[b,a%b];return a<0n?-a:a;}
  function rank(rows){
    const a=rows.map(row=>row.slice());let r=0;
    for(let j=0;j<10 && r<a.length;j++){
      const pivot=a.findIndex((row,i)=>i>=r && row[j]!==0n);
      if(pivot<0)continue;
      [a[pivot],a[r]]=[a[r],a[pivot]];
      for(let i=r+1;i<a.length;i++)if(a[i][j]!==0n){
        const s=a[r][j],t=a[i][j];
        a[i]=a[i].map((value,k)=>s*value-t*a[r][k]);
        const factor=a[i].reduce(gcd,0n);
        if(factor>1n)a[i]=a[i].map(x=>x/factor);
      }
      r++;
    }
    return r;
  }
  function determinant(rows){
    const a=rows.map(row=>row.slice());let sign=1n,last=1n;
    for(let k=0;k<a.length-1;k++){
      const pivot=a.findIndex((row,i)=>i>=k && row[k]!==0n);
      if(pivot<0)return 0n;
      if(pivot!==k){[a[pivot],a[k]]=[a[k],a[pivot]];sign=-sign;}
      for(let i=k+1;i<a.length;i++)for(let j=k+1;j<a.length;j++){
        const v=a[k][k]*a[i][j]-a[i][k]*a[k][j];if(v%last!==0n)throw Error('Bareiss division');
        a[i][j]=v/last;
      }
      last=a[k][k];
    }
    return sign*a.at(-1).at(-1);
  }
  let pairRanks=0;
  function siblingRank(node,active){
    if(node.root!==undefined)return;
    const children=Object.keys(node.children).map(Number);
    for(let i=0;i<children.length;i++)for(let j=0;j<i;j++){
      if(rank([...active,children[i],children[j]].map(k=>F[k]))!==active.length+2)
        throw Error('dependent sibling rows at '+active+' / '+children[i]+' / '+children[j]);
      pairRanks++;
    }
    for(const g of children)siblingRank(node.children[g],[...active,g]);
  }
  siblingRank(tree,[]);
  const volumes=tri.simplices.map(s=>{const d=determinant(s.map(i=>V[i]));if(d===0n)throw Error('degenerate simplex');return d>0n?d:-d;});
  const total=volumes.reduce((s,v)=>s+v,0n);
  const denominator=BigInt(poly.scale)**10n;
  const factor=gcd(total,denominator);
  return {sibling_pairs:pairRanks,simplex_count:volumes.length,determinants:volumes.map(String),sum_determinants:String(total),fraction_of_standard_simplex:[String(total/factor),String(denominator/factor)]};
}
function checkLeaf(points,policies,edges){
 const D=15360, bound=D*D/25;
 const M=Array.from({length:10},()=>Array(10).fill(0n));let total=0n;
 if(!Array.isArray(policies)||policies.length===0)throw Error("empty policies");
 for(let [w,codes]of policies){const z=BigInt(w);if(z<=0n||codes.length!==10)throw Error("policy");total+=z;
 const H=points.map((p,i)=>{let s=codes[i];if(!Number.isSafeInteger(s)||s<0||s>=10240)throw Error("code");
 const m=s%1024,pivot=Math.floor(s/1024);if((m>>pivot)&1)throw Error("pivot saturated");
 const h=p.map((x,i)=>((m>>i)&1)?x:0);h[pivot]=D/2-h.reduce((x,y)=>x+y,0);
 if(h.some((x,j)=>!Number.isSafeInteger(x)||x<0||x>p[j])||h.reduce((x,y)=>x+y,0)!==D/2)throw Error("infeasible half");return h;});
 const N=H.map(h=>{const v=Array(10).fill(0);for(const [u,w] of edges){v[u]+=h[w];v[w]+=h[u];}return v;});
 for(let i=0;i<10;i++)for(let j=0;j<=i;j++)M[i][j]+=z*BigInt(N[i].reduce((s,v,k)=>s+v*H[j][k],0));
 }
 for(let i=0;i<10;i++)for(let j=0;j<=i;j++)if(M[i][j]>total*BigInt(bound))throw Error("weighted cross cost");
 return 55;
}


function sparseVolume(poly,tri,volume,baseline,coverage,getOriginal,verifyLeaf) {
  const complete=new Set([...coverage.proper_leaf_cone_roots,...coverage.direct_newly_completed]);
  const unresolved=Object.keys(baseline.witnesses).map(Number).filter(n=>!complete.has(n)).sort((a,b)=>a-b);
  if (tri.simplices.length-unresolved.length!==coverage.total_computational_coverage) throw Error('inconsistent exact complement');
  const edges=poly.graphs.find(g=>g.key===poly.target).edges;
  const details=[];
  let denomBits=0;
  for (const id of unresolved) {
    const tree=getOriginal(id);
    const levels=[],stats={positive:0,pending:0,weighted_pairs:0};
    function walk(node,points,depth){
      if(node.policies){verifyLeaf(points,node.policies,edges);stats.positive++;stats.weighted_pairs+=55;return;}
      if(!node.children){levels.push(depth);stats.pending++;return;}
      const [i,j]=node.edge,points0=points.slice(),points1=points.slice();
      const midpoint=points[i].map((x,k)=>(x+points[j][k])/2);
      if(i===j||node.children.length!==2||!midpoint.every(Number.isSafeInteger))throw Error('invalid equal-volume split');
      points0[j]=midpoint;points1[i]=midpoint;
      walk(node.children[0],points0,depth+1);walk(node.children[1],points1,depth+1);
    }
    walk(tree,tri.simplices[id].map(i=>poly.vertices[i].map(x=>x*256)),0);
    const bits=Math.max(0,...levels),numerator=levels.reduce((s,d)=>s+(1n<<BigInt(bits-d)),0n);
    details.push({root:id,...stats,depth:bits,numerator:`${numerator}`,determinant:volume.determinants[id]});
    denomBits=Math.max(denomBits,bits);
  }
  function fraction(a,b){let x=a,y=b;while(y)[x,y]=[y,x%y];return [String(a/x),String(b/x)];}
  const total=BigInt(volume.sum_determinants);
  const directRemaining=details.reduce((z,s)=>z+BigInt(s.determinant),0n);
  const scaled=total<<BigInt(denomBits);
  const open=details.reduce((z,s)=>z+((BigInt(s.determinant)*BigInt(s.numerator))<<BigInt(denomBits-s.depth)),0n);
  return {roots_known:coverage.total_computational_coverage,roots_remaining:details.length,verified_original_partial_leaves:details.reduce((s,d)=>s+d.positive,0),verified_weighted_pairs:details.reduce((s,d)=>s+d.weighted_pairs,0),unresolved_dyadic_subtrees:details.reduce((s,d)=>s+d.pending,0),known_whole_roots_covered_volume:fraction(total-directRemaining,total),upper_bound_on_unresolved_volume:fraction(open,scaled),certified_covered_volume:fraction(scaled-open,scaled),root_details:details};
}
const poly = JSON.parse(pin("../../polytope.json",geom.geometry["polytope.json"]));
const tri = JSON.parse(pin("../../triangulation.json",geom.geometry["triangulation.json"]));
const tree = JSON.parse(pin("../coning-tree.json",geom.files["coning-tree.json"]));
const volume = geometricVolumes(poly,tri,tree);
const baseline = "symmetry-947/certificate.json";
const originals = JSON.parse(pin("../../"+baseline,sources.original_replay_inputs[baseline]));
const snapshot = JSON.parse(pin("./snapshot-968.json",sources.coverage_input));
function readPartial(n) {
  if (n === sources.uncertified_input.root) return {pending:true};
  const file = "hosted-regions/root-"+n+".json";
  const raw = pin("../../"+file,sources.original_replay_inputs[file]);
  return JSON.parse(raw.replace(/(\[\s*)([0-9]+)(\s*,\s*\[)/g,'$1"$2"$3'))[n];
}
const result = sparseVolume(poly,tri,volume,originals,snapshot,readPartial,checkLeaf);
assert.deepEqual({...volume,sparse_coverage:result},JSON.parse(read("./volume.json")));
const {determinants,...geometrySummary} = volume;
const {root_details,...coverageSummary} = result;
console.log(JSON.stringify({geometry:geometrySummary,coverage:coverageSummary},null,2));
