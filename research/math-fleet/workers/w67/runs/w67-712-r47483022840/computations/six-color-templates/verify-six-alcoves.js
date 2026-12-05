"use strict";
function auditAlcoves(C){
 const ok=(v,m)=>{if(!v)throw Error(m);},equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 function bareiss(m){
   const t=m.map(row=>row.slice());let s=1,last=1;
   for(let k=0;k<t.length-1;k++){
     let j=k;while(j<t.length&&t[j][k]===0)j++;if(j===t.length)return 0;
     if(j!==k){[t[j],t[k]]=[t[k],t[j]];s=-s;}
     const p=t[k][k];for(let r=k+1;r<t.length;r++)for(let c=k+1;c<t.length;c++){
       let v=t[r][c]*p-t[r][k]*t[k][c];ok(v%last===0,"nonintegral Bareiss step");t[r][c]=v/last;
     }last=p;
   }return s*t.at(-1).at(-1);
 }
 const ranks=[1,2,3,4,5],all=[];
 function perm(){let desc=0;for(let i=0;i<4;i++)desc+=Number(ranks[i]>ranks[i+1]);
  if(desc===2)all.push(ranks.slice());let i=3;while(i>=0&&ranks[i]>ranks[i+1])i--;if(i<0)return false;
  let j=4;while(ranks[j]<ranks[i])j--;[ranks[i],ranks[j]]=[ranks[j],ranks[i]];
  for(let l=i+1,r=4;l<r;l++,r--)[ranks[l],ranks[r]]=[ranks[r],ranks[l]];return true;}
 while(perm()){}
 ok(equal(C.cells.map(c=>c.seq),all)&&all.length===66,"incomplete catalog");
 const initial=[];for(let i=1;i<=5;i++)initial.push([i-1,i,1],[i,i-1,0]);initial.push([0,5,3],[5,0,-2]);
 ok(equal(initial,C.initial),"incorrect domain");
 const evalRow=([i,j,k],y)=>k+y[i]-y[j];
 const determinants={},maximalPaths={};let kernelChecks=0,facets=0,internal=0,leaves=0,unitGaps=0;
 for(const c of C.cells) {
   const p=[0,...c.seq,0],sixths=[0];let carry=0;
   for(let i=1;i<=6;i++){if(p[i]<p[i-1])carry++;sixths.push(6*carry+p[i]);}
   ok(sixths[6]===18,"wrong winding");
   for(let h=0;h<6;h++){
     const y=sixths.map(v=>Math.floor((v+5-h)/6)),ray=y.slice(1).map((v,i)=>v-y[i]);
     ok(equal(ray,c.rays[h])&&equal(y.slice(0,6),c.Y[h]),"independent rounding disagrees");
     ok(ray.reduce((s,x)=>s+x,0)===3&&ray.every(x=>x===0||x===1),"not a hypersimplex vertex");
     for(let i=0;i<6;i++){ok(evalRow(c.facets[i],y)===Number(h===i),"bad barycentric affine formula");kernelChecks++;}
   }
   const raw=c.rays.slice(1).map(r=>r.slice(0,5).map((v,i)=>v-c.rays[0][i]));
   const d=bareiss(raw);ok(Math.abs(d)===1&&d===c.orientation,"signed determinant");
   determinants[d]=(determinants[d]||0)+1;
 }
 const leafIds=new Set();
 function verify(t,rows,depth){
   if(Object.hasOwn(t,"id")){
     ok(t.id>=0&&t.id<66&&!leafIds.has(t.id),"duplicate leaf");leafIds.add(t.id);leaves++;
     maximalPaths[depth]=(maximalPaths[depth]||0)+1;
     const cell=C.cells[t.id];
     for(let i=0;i<6;i++){
       let current=cell.facets[i][0],cost=0;
       const proof=t.witness[i];if(proof.length===1)unitGaps++;
       for(const index of proof){
         const edge=rows[index];ok(edge&&edge[0]===current,"bad inference chain");
         current=edge[1];cost+=edge[2];
       }ok(current===cell.facets[i][1]&&cost<=cell.facets[i][2],"branch does not imply facet");
       facets++;
     }
     for(const z of rows.slice(initial.length)){
       const v=cell.Y.map(y=>evalRow(z,y));ok(v.every(x=>x>=0)&&v.some(x=>x>0),"wrong open side");
     }return;
   }
   internal++;const [a,b,k]=t.v;ok(Number.isInteger(k)&&a!==b&&a>=0&&a<6&&b>=0&&b<6,"invalid wall");
   verify(t.left,[...rows,[a,b,k]],depth+1);
   verify(t.right,[...rows,[b,a,-k]],depth+1);
 }
 verify(C.tree,initial,0);
 const cubeSlice=3**5-6*2**5+15*1**5;
 ok(internal===65&&leaves===66&&cubeSlice===leaves&&unitGaps===396,"count mismatch");
 return {cells:leaves,branch_nodes:internal,depths:maximalPaths,checked_direct_facet_certificates:facets,
  affine_coordinate_identities:kernelChecks,determinant_sign_counts:determinants,
  normalized_lattice_volume:cubeSlice,coordinate_volume:"11/20",intrinsic_volume:"11*sqrt(6)/20",
  acyclic_closed_halfspace_tree:true,permutation_order:"lexicographic",
  proof:"Each node covers its parent by opposite closed halfspaces; the path inequalities imply all six affine barycentric gaps. At each leaf the exact gap matrix on the six affinely independent rays is the identity. The barycentric gaps therefore reconstruct every point on that branch. Strict separation of relative interiors follows from the checked nontrivial wall inequality on every cell vertex."};
}
const fs=require("node:fs");
const c=JSON.parse(fs.readFileSync(process.argv[2]||"six-alcoves.json","utf8"));
console.log(JSON.stringify(auditAlcoves(c),null,2));
