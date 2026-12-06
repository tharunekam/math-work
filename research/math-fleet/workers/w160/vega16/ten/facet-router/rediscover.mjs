import {readFileSync} from "node:fs";
import assert from "node:assert/strict";
const read = p => JSON.parse(readFileSync(new URL(p, import.meta.url)));
function routerSkeleton(poly,tri){
 const V=poly.vertices,F=poly.constraints,cells=tri.simplices;
 const ip=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0),zeros=F.map(f=>V.map(v=>ip(v,f)===0)),stats={nodes:0,leaves:0,roots:new Set(),same:0,lower_face_implications:0,empty_face_implications:0,facet_instances:0,largest_children:0,terminal_singletons:0};const shape={};
 function go(active,face,anc,indices){stats.nodes++;const k=active[0].v.length;if(active.some(q=>q.v.length!==k))throw Error("dimension");
 const allowed=active[0].v.filter(n=>active.every(q=>q.v.includes(n)));if(!allowed.length)throw Error("no cone apex");const apex=allowed[0];if(!face.includes(apex))throw Error("apex outside face");
 if(k===1){if(active.length!==1||face.length!==1||active[0].v[0]!==face[0])throw Error("bad terminal");stats.leaves++;stats.roots.add(active[0].idx);return {v:apex,root:active[0].idx,anc:indices};}
 const groups=new Map(),candidate=[];
 for(let j=0;j<F.length;j++){if(zeros[j][apex])continue;let zs=face.filter(i=>zeros[j][i]),zskey=zs.join(",");
 const matching=active.filter(t=>t.v.every(i=>i===apex||zeros[j][i])).map(t=>({v:t.v.filter(i=>i!==apex),idx:t.idx}));candidate.push({j,zs,key:zskey});
 if(matching.length&&!groups.has(zskey))groups.set(zskey,{j,zs,matching});}
 const tally=[...groups.values()].flatMap(q=>q.matching.map(x=>x.idx));if(tally.length!==active.length||new Set(tally).size!==active.length)throw Error("star partition "+k+" "+active.length);
 const map={};for(let c of candidate){let g=groups.get(c.key);if(!g){g=[...groups.values()].find(q=>c.zs.every(x=>q.zs.includes(x)));if(!g)throw Error("missing subface implicate");if(c.zs.length)stats.lower_face_implications++;else stats.empty_face_implications++;}
 if(g.j===c.j)stats.same++;map[c.j]=g.j;}
 const children={};for(let g of groups.values()){const S=new Set(g.matching.flatMap(q=>q.v));if(g.zs.length!==S.size||!g.zs.every(v=>S.has(v)))throw Error("missing face vertices");children[g.j]=go(g.matching,g.zs,[...anc,apex],[...indices,g.j]);}stats.facet_instances+=groups.size;stats.largest_children=Math.max(stats.largest_children,groups.size);return{v:apex,route:map,children};}
 const tree=go(cells.map((v,idx)=>({v,idx})),V.map((_,i)=>i),[],[]);
 return {tree,stats:{...stats,roots:stats.roots.size}};}
function faceCertificates(poly, tree){
 const F=poly.constraints,V=poly.vertices,dot=(a,b)=>a.reduce((s,x,j)=>s+x*b[j],0),facets=F.map(f=>V.map(v=>dot(f,v))),gcd=(a,b)=>{if(a<0n)a=-a;if(b<0n)b=-b;while(b){let r=a%b;a=b;b=r;}return a;};
 function independent(rows){const piv=[],indices=[];for(let i=0;i<rows.length;i++){let u=rows[i].slice();for(let [p,w]of piv){let a=u[p];for(let k=0;k<u.length;k++)u[k]-=a*w[k];}let p=u.findIndex(v=>Math.abs(v)>1e-8);if(p>=0){let scale=u[p];u=u.map(v=>v/scale);piv.push([p,u]);indices.push(i);}}return indices;}
 function solve(mat,v){let n=v.length,A=mat.map((r,i)=>[...r,v[i]]);for(let k=0;k<n;k++){let p=k;for(let j=k+1;j<n;j++)if(Math.abs(A[j][k])>Math.abs(A[p][k]))p=j;if(Math.abs(A[p][k])<1e-8)return null;[A[k],A[p]]=[A[p],A[k]];let t=A[k][k];for(let l=k;l<=n;l++)A[k][l]/=t;for(let j=0;j<n;j++)if(j!==k){let c=A[j][k];for(let l=k;l<=n;l++)A[j][l]-=c*A[k][l];}}return A.map(r=>r[n]);}
 function dual(rows,target){const n=rows.length,N=target.length,unit=target.map((_,i)=>target.map((_,j)=>Number(i===j))),A=rows.concat(unit),ix=target.map((_,i)=>n+i);for(let iteration=0;iteration<300;iteration++){const B=target.map((_,i)=>ix.map(k=>A[k][i])),x=solve(B,target),y=solve(ix.map(k=>A[k]),ix.map(k=>k>=n?-1:0));if(!x||!y)return null;let e=-1;for(let j=0;j<A.length;j++)if(!ix.includes(j)&&(j>=n?-1:0)-dot(y,A[j])>1e-8){e=j;break;}
 if(e<0){if(x.some((v,i)=>ix[i]>=n&&v>1e-7))return null;return ix.filter((k,i)=>k<n&&x[i]>1e-8);}
 let vec=solve(B,A[e]),r=-1;for(let i=0;i<N;i++)if(vec[i]>1e-8&&(r<0||x[i]/vec[i]<x[r]/vec[r]-1e-8||Math.abs(x[i]/vec[i]-x[r]/vec[r])<1e-8&&ix[i]<ix[r]))r=i;if(r<0)return null;ix[r]=e;}return null;}
 function det(mat){let n=mat.length,A=mat.map(r=>r.map(BigInt)),den=1n,sgn=1n;if(!n)return 1n;for(let i=0;i<n-1;i++){let p=i;while(p<n&&A[p][i]===0n)p++;if(p===n)return 0n;if(i!==p){[A[i],A[p]]=[A[p],A[i]];sgn=-sgn;}let v=A[i][i];for(let j=i+1;j<n;j++)for(let k=i+1;k<n;k++)A[j][k]=(A[j][k]*v-A[j][i]*A[i][k])/den;den=v;}return sgn*A[n-1][n-1];}
 function exact(rows,axis,target){let k=rows.length;if(!k)return target.every(x=>x===0)?{den:1n,nums:[]}:null;let cols=independent(axis.map((_,j)=>rows.map(r=>r[j])));if(cols.length!==k)throw Error("dependent support");let A=cols.map(j=>rows.map(r=>r[j])),den=det(A),nums=rows.map((_,i)=>det(A.map((r,a)=>r.map((v,j)=>j===i?target[cols[a]]:v))));if(den<0n){den=-den;nums=nums.map(x=>-x);}let h=nums.reduce(gcd,den);den/=h;nums=nums.map(x=>x/h);for(let j=0;j<axis.length;j++)if(nums.reduce((s,v,i)=>s+v*BigInt(rows[i][j]),0n)!==den*BigInt(target[j]))throw Error("exact row");return{den,nums};}
 const seen=new Map(),states=[],facetProofs=[];
 function visit(node,ids,anc){const k=10-anc.length,key=ids.join(",");if(!seen.has(key)){const basis=independent(ids.map(i=>V[i])).map(j=>ids[j]);if(basis.length!==k)throw Error("face rank");const generators=[],keySet=new Set();for(let f=0;f<F.length;f++){let z=ids.filter(i=>facets[f][i]===0);if(independent(z.map(i=>V[i])).length===k-1&&!keySet.has(z.join(","))){keySet.add(z.join(","));generators.push(f);}}
 const face={id:states.length,vertices:ids,basis,facets:generators,factors:{}};seen.set(key,face);states.push(face);
 if(k>1){let rows=generators.map(g=>basis.map(i=>facets[g][i]));for(let r=0;r<F.length;r++){let val=basis.map(i=>facets[r][i]);if(val.every(x=>x===0)){face.factors[r]=[];continue;}let own=generators.indexOf(r);
 let support=own>=0?[own]:dual(rows,val);if(!support||!support.length)throw Error("no nonnegative factorization at face "+key+" row "+r);let exactRow=exact(support.map(u=>rows[u]),basis,val);if(exactRow.nums.some(z=>z<=0n))throw Error("positive multipliers");let check=ids.every(i=>exactRow.nums.reduce((s,n,j)=>s+n*BigInt(facets[generators[support[j]]][i]),0n)===exactRow.den*BigInt(facets[r][i]));if(!check)throw Error("other face vertices");face.factors[r]=[exactRow.den.toString(),support.map((u,j)=>[generators[u],exactRow.nums[j].toString()])];}}}
 const face=seen.get(key);if("root" in node)return;for(let [f,next]of Object.entries(node.children))visit(next,ids.filter(i=>facets[f][i]===0),[...anc,+f]);}
 visit(tree,V.map((_,i)=>i),[]);return states;}

const poly = read("../polytope.json");
const tri = read("../triangulation.json");
const {tree} = routerSkeleton(poly,tri);
const states = faceCertificates(poly,tree);
const wanted = read("./bindings.json").face_parts.flatMap(name => read("./" + name));
assert.deepEqual(states,wanted);
function removeHeuristicHints(node) {
  if (node.root !== undefined) return {v:node.v,root:node.root};
  return {v:node.v,children:Object.fromEntries(Object.entries(node.children).map(([g,c])=>[g,removeHeuristicHints(c)]))};
}
assert.deepEqual(removeHeuristicHints(tree),read("./coning-tree.json"));
console.log(JSON.stringify({reproduced_faces:states.length,full_simplices:tri.simplices.length}));
