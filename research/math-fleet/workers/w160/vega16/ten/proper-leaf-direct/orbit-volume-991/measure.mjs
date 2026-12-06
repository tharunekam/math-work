import {execFileSync} from 'node:child_process';
import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import assert from 'node:assert/strict';
const read=f=>readFileSync(new URL(f,import.meta.url),'utf8');
const meta=JSON.parse(read('./review.json')),certificate=JSON.parse(read('./cuts.json'));
function git(label){const s=meta.inputs[label];const b=execFileSync('git',['show',s.commit+':'+s.path],{maxBuffer:8e6});assert.equal(b.length,s.bytes);assert.equal(createHash('sha256').update(b).digest('hex'),s.sha256);assert.equal(createHash('sha1').update('blob '+b.length+'\0').update(b).digest('hex'),s.git_blob);return b.toString('utf8');}
function sparseVolume(poly,tri,volume,baseline,coverage,getOriginal,verifyLeaf) {
  const complete=new Set([...coverage.proper_leaf_cone_roots,...coverage.direct_newly_completed,...(coverage.additional_whole_root_certificates||[]).flatMap(c=>c.roots)]);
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


function determinants(poly,tri){function det(input){const m=input.map(r=>r.map(BigInt));let d=1n,sign=1n;for(let k=0;k<10;k++){let p=k;while(p<10&&!m[p][k])p++;if(p===10)return 0n;if(p!==k){[m[p],m[k]]=[m[k],m[p]];sign=-sign;}const pivot=m[k][k];for(let i=k+1;i<10;i++){for(let j=k+1;j<10;j++){const z=m[i][j]*pivot-m[i][k]*m[k][j];if(z%d)throw Error("nonintegral determinant");m[i][j]=z/d;}m[i][k]=0n;}d=pivot;}return sign*d;}const determinants=tri.simplices.map(c=>{let z=det(c.map(i=>poly.vertices[i]));if(z===0n)throw Error("degenerate");return String(z<0n?-z:z)});return{determinants,sum_determinants:String(determinants.reduce((a,b)=>a+BigInt(b),0n))};}
function verifyOrbit(rays,poly,tri,forms,report,weights,cuts){const assert=(b,s)=>{if(!b)throw Error(s);},dot=(a,b)=>a.reduce((s,x,i)=>s+BigInt(x)*BigInt(b[i]),0n),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);const E=poly.graphs.find(g=>g.key===poly.target).edges,ids=report.root_details.map(x=>x.root),group=rays;assert(rays.length===4&&new Set(rays.map(p=>p.join())).size===4,"group size");for(const p of group){assert(p.length===10&&new Set(p).size===10&&p.every(v=>v>=0&&v<10),"permutation");assert(E.every(([u,v])=>E.some(([a,b])=>(u===p[a]&&v===p[b])||(u===p[b]&&v===p[a])))&&poly.constraints.every(r=>poly.constraints.some(s=>eq(s,p.map(k=>r[k])))),"domain");assert(group.every(q=>group.some(z=>eq(z,p.map(i=>q[i])))),"group closure");}assert(eq(group[0],[0,1,2,3,4,5,6,7,8,9]),"identity");
 let orientations=0;for(let n=0;n<1006;n++){const v=tri.simplices[n].map(i=>poly.vertices[i]);for(let i=0;i<10;i++)for(let j=0;j<10;j++){const x=dot(forms[n][i],v[j]);assert(i===j?x>0n:x===0n,"facet");orientations++;}}
 const matrices={},ind=new Set();for(const s of ids)for(let a=1;a<4;a++)for(const j of ids){const v=tri.simplices[s].map(i=>group[a].map(k=>poly.vertices[i][k])),key=[s,a,j].join(",");matrices[key]=forms[j].map(row=>v.map(x=>dot(row,x)));if(cuts.duals[key]){test(matrices[key],cuts.duals[key]);ind.add(key);}}
 function test(M,terms){assert(terms.length&&terms.every(([i,w])=>Number.isSafeInteger(i)&&i>=0&&i<M.length&&/^[1-9][0-9]*$/.test(w)),"positive dual");for(let v=0;v<10;v++)assert(terms.reduce((s,[k,w])=>s+BigInt(w)*M[k][v],0n)<=0n,"nonpositive combination");}
 let all=0,weight_pass=0,single=0,joint=0;for(const s of ids)for(const i of ids)for(const j of ids)for(const k of ids){all++;const t=[s,i,j,k];if(t.reduce((v,n)=>v+weights[n],0)>=4){weight_pass++;continue;}const keys=[[s,1,i],[s,2,j],[s,3,k]].map(v=>v.join(","));if(keys.some(v=>ind.has(v))){single++;continue;}const z=cuts.multis[t.join(",")];assert(z,"missing tuple");test(keys.flatMap(v=>matrices[v]),z);joint++;}
 const bits=Math.max(...report.root_details.map(v=>v.depth)),sum=report.root_details.reduce((s,r)=>s+BigInt(weights[r.root])*BigInt(r.determinant)*BigInt(r.numerator)*(1n<<BigInt(bits-r.depth)),0n);return{orientations,all,weight_pass,single,joint,distinct_single:ind.size,scaled_upper:String(sum),scale_bits:bits};}
const P=JSON.parse(git('polytope')),T=JSON.parse(git('triangulation')),F=JSON.parse(git('forms')),v=determinants(P,T);
const original=JSON.parse(git('original59')),coverage=JSON.parse(git('ledger'));
function partial(n){if(n===289)return {pending:true};const s=git('root'+n);return JSON.parse(s.replace(/(\[\s*)([0-9]+)(\s*,\s*\[)/g,'$1"$2"$3'))[n];}
const R=sparseVolume(P,T,v,original,coverage,partial,checkLeaf);assert.deepEqual(R,JSON.parse(read('./partial-volume.json')));
const Q=verifyOrbit(certificate.permutations,P,T,F,R,certificate.weights,certificate);assert.deepEqual(Q,meta.checked_orbit);
const den=BigInt(v.sum_determinants) << BigInt(Q.scale_bits),unc=BigInt(Q.scaled_upper);
assert.equal(unc*BigInt(meta.common_denominator),BigInt(meta.open_numerator)*den);
assert.equal((den-unc)*BigInt(meta.common_denominator),BigInt(meta.covered_numerator)*den);
console.log(JSON.stringify({known:coverage.total_computational_coverage,positive_subcells:R.verified_original_partial_leaves,cross_inequalities:R.verified_weighted_pairs,orbit:Q,covered:[meta.covered_numerator,meta.common_denominator]}));
