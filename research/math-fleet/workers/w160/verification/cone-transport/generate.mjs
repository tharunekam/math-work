import fs from "node:fs";
import path from "node:path";
import {replay} from "./replay-core.mjs";

function findPlan(inp,root,N=4,maxNodes=200) {
 const {P,T,F,A,donors}=inp;const V=T[root].map(i=>P[i]);
 const dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0);
 const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
 const norm=v=>{let g=v.reduce((a,b)=>gcd(a,Math.abs(b)),0);return g?v.map(x=>x/g):v};
 const reps=[];
 for (const d of donors)for(let id=0;id<A.length;id++){const g=A[id],Vg=V.map(p=>g.map(i=>p[i]));const C=F[d].map(f=>Vg.map(p=>dot(f,p))).filter(c=>c.some(x=>x<0));let bad=new Set(C.flatMap(c=>c.flatMap((x,i)=>x<0?[i]:[])));if(bad.size<=N)reps.push({d,id,C,bad});}
 const key=p=>p.join(",");
 const same=(x,y)=>x.every((v,j)=>v===y[j]);
 function rank(rows) {const A=rows.map(a=>a.slice());let r=0;for(let j=0;j<N;j++){let k=r;while(k<A.length&&Math.abs(A[k][j])<1e-8)k++;if(k===A.length)continue;[A[r],A[k]]=[A[k],A[r]];const h=A[r][j];for(let c=j;c<N;c++)A[r][c]/=h;for(let z=r+1;z<A.length;z++){const t=A[z][j];for(let c=j;c<N;c++)A[z][c]-=t*A[r][c];}r++;if(r===A.length)break;}return r;}
 function wrap(points,planes){points.planes=planes;return points;}
 function clip(p,f){const v=p.map(x=>dot(f,x));if(v.every(n=>n>=0))return p;if(v.every(n=>n<=0))return wrap(p.filter((_,i)=>v[i]===0),[...p.planes,f]);let out=p.filter((_,i)=>v[i]>=0);const seen=new Set(out.map(key)),old=p.planes;
 for(let i=0;i<p.length;i++)for(let j=0;j<i;j++){if(v[i]*v[j]>=0)continue;const shared=old.filter(h=>dot(h,p[i])===0&&dot(h,p[j])===0);if(shared.length<N-2||rank(shared)<N-2)continue;const w=norm(p[i].map((a,k)=>Math.abs(v[j])*a+Math.abs(v[i])*p[j][k]));if(w.some(x=>!Number.isSafeInteger(x)))throw Error("unsafe vertex");if(!seen.has(key(w))){out.push(w);seen.add(key(w));}}
 return wrap(out,[...old,f]);}
 const interior=p=>p.length>=N&&rank(p)===N;
 const unit=Array.from({length:N},(_,i)=>Array.from({length:N},(_,j)=>Number(i===j)));const start=wrap(unit,unit.slice()),notes=[];
 function select(start,left,seq,all){if(!left){all.push([...seq]);return;}for(let i=start;i<=10-left;i++){seq.push(i);select(i+1,left-1,seq,all);seq.pop();}}const all=[];select(0,N,[],all);
 let best=null;
 for(const S of all){let R=[];
  for(const item of reps){if([...item.bad].some(z=>!S.includes(z)))continue;let cuts=item.C.map(c=>norm(S.map(z=>c[z])));if(cuts.some(x=>x.every(v=>v<=0)&&x.some(v=>v<0)))continue;
    let R0=start;for(const f of cuts){R0=clip(R0,f);if(!interior(R0))break;}if(interior(R0))R.push({d:item.d,a:item.id,cuts,poly:R0});}
  if(R.length===0||start.some(x=>!R.some(q=>q.cuts.every(f=>dot(f,x)>=0))))continue;
  let visits=0;const go=(p,options)=>{if(++visits>maxNodes)return null;let viable=[];for(const q of options){if(p.every(v=>q.cuts.every(f=>dot(f,v)>=0)))return {d:q.d,a:q.a};let h=p;for(const f of q.cuts){h=clip(h,f);if(!interior(h))break;}if(interior(h))viable.push(q);}
  const center=p[0].map((_,j)=>p.reduce((a,b)=>a+b[j],0));if(!viable.some(q=>q.cuts.every(f=>dot(f,center)>=0)))return null;
  let planes=new Map();for(const q of viable)for(const f of q.cuts){if(p.some(v=>dot(f,v)>0)&&p.some(v=>dot(f,v)<0)){let n=f.find(x=>x)!==undefined&&f.find(x=>x)<0?f.map(x=>-x):f;planes.set(key(n),n);}}
  if(!planes.size)return null;let b=null,bscore=-100000;for(const c of planes.values()){let L=clip(p,c),R=clip(p,c.map(x=>-x));if(!interior(L)||!interior(R))continue;let sc=0;for(let side of [L,R]){if(viable.some(q=>side.every(v=>q.cuts.every(f=>dot(f,v)>=0))))sc+=100;else sc+=10*Math.max(...viable.map(q=>side.filter(v=>q.cuts.every(f=>dot(f,v)>=0)).length/side.length));}if(sc>bscore){bscore=sc;b={c,L,R};}}if(!b)return null;const yes=go(b.L,viable);if(!yes)return null;const no=go(b.R,viable);if(!no)return null;return{c:b.c,yes,no};};
  let tree=go(start,R);if(tree&&(best===null||visits<best.visits)){best={root,S,visits,tree};if(visits<=3)return best;}
 }return best;
}

function certify(inp, plan) {
 const {P,T,F,A}=inp;
 const gcd=(a,b)=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b){let t=a%b;a=b;b=t;}return a;};
 const mulSum=(r,v)=>r.reduce((s,x,i)=>s+BigInt(x)*BigInt(v[i]),0n);
 const dot=(r,v)=>r.reduce((s,x,i)=>s+x*v[i],0);
 const S=plan.S,N=S.length;const basis=Array.from({length:N},(_,i)=>Array.from({length:N},(_,j)=>Number(i===j)));
 let leaves=0, dualCount=0, allRows=0, directCols=0;const matrices={};
 function matrix(d,action){const key=d+"/"+action;if(matrices[key])return matrices[key];const G=A[action],centers=T[plan.root],donor=T[d];
   const diagonal=F[d].map((f,k)=>mulSum(f,P[donor[k]]));if(diagonal.some(x=>x<=0n))throw Error("oriented denominator");
   const raw=centers.map(v=>F[d].map(f=>mulSum(f,G.map(j=>P[v][j]))));
   let D=1n;for(let row of raw)for(let k=0;k<10;k++){let b=diagonal[k]/gcd(diagonal[k],row[k]);D=D*b/gcd(D,b);}
   const M=raw.map(r=>r.map((x,k)=>x*D/diagonal[k]));
   for(let i=0;i<10;i++){if(M[i].reduce((a,b)=>a+b,0n)!==D)throw Error("sum");for(let j=0;j<10;j++)if(M[i].reduce((s,k,l)=>s+k*BigInt(P[donor[l]][j]),0n)!==D*BigInt(P[centers[i]][G[j]]))throw Error("coordinate");}
   const safe=x=>{if(x>BigInt(Number.MAX_SAFE_INTEGER)||x< -BigInt(Number.MAX_SAFE_INTEGER))throw Error("range");return Number(x);};
   return matrices[key]={D:safe(D),m:M.map(row=>row.map(safe)),donor:d,action};}
 function det(mat){const a=mat.map(r=>r.map(BigInt)),n=a.length;let previous=1n,sgn=1n;for(let j=0;j<n-1;j++){let k=j;while(k<n&&a[k][j]===0n)k++;if(k===n)return 0n;if(k!==j){[a[k],a[j]]=[a[j],a[k]];sgn=-sgn;}let p=a[j][j];for(let i=j+1;i<n;i++)for(let l=j+1;l<n;l++){let u=a[i][l]*p-a[i][j]*a[j][l];if(u%previous!==0n)throw Error("Bareiss divisibility");a[i][l]=u/previous;}previous=p;}return sgn*a[n-1][n-1];}
 function floatCandidate(rows,ids,c){let a=basis.map((_,j)=>[...ids.map(i=>rows[i][j]),c[j]]);for(let j=0;j<N;j++){let k=j;for(let i=j+1;i<N;i++)if(Math.abs(a[i][j])>Math.abs(a[k][j]))k=i;if(Math.abs(a[k][j])<1e-10)return false;[a[j],a[k]]=[a[k],a[j]];const p=a[j][j];for(let l=j;l<=N;l++)a[j][l]/=p;for(let i=0;i<N;i++)if(i!==j){const m=a[i][j];for(let l=j;l<=N;l++)a[i][l]-=m*a[j][l];}}
  return a.every(row=>row[N]>=-1e-8);}
function primalBasis(rows,v){
 const n=rows.length;const signs=v.map(x=>x<0?-1:1);const b=v.map(Math.abs);
 const A=[...rows.map(r=>r.map((x,i)=>x*signs[i])),...basis];
 let ix=basis.map((_,i)=>n+i);
 function solve(mat,rhs){let m=mat.map((r,i)=>[...r,rhs[i]]);for(let i=0;i<N;i++){let p=i;for(let j=i+1;j<N;j++)if(Math.abs(m[j][i])>Math.abs(m[p][i]))p=j;if(Math.abs(m[p][i])<1e-9)return null;[m[i],m[p]]=[m[p],m[i]];let q=m[i][i];for(let k=i;k<=N;k++)m[i][k]/=q;for(let j=0;j<N;j++)if(j!==i){q=m[j][i];for(let k=i;k<=N;k++)m[j][k]-=q*m[i][k];}}return m.map(r=>r[N]);}
 for(let step=0;step<200;step++){const B=basis.map((_,i)=>ix.map(j=>A[j][i])),XB=solve(B,b);if(!XB)return null;
 const dual=solve(ix.map(j=>A[j]),ix.map(j=>j>=n?-1:0));if(!dual)return null;
 let enter=-1;for(let j=0;j<A.length;j++)if(!ix.includes(j)&&(j>=n?-1:0)-dot(dual,A[j])>1e-7){enter=j;break;}
 if(enter<0){if(XB.some((x,i)=>ix[i]>=n&&x>1e-7))return null;
 for(let i=0;i<N;i++)if(ix[i]>=n){const current=basis.map((_,k)=>ix.map(j=>A[j][k]));let found=-1;for(let j=0;j<n;j++)if(!ix.includes(j)){let d=solve(current,A[j]);if(d&&Math.abs(d[i])>1e-8){found=j;break;}}if(found<0)return null;ix[i]=found;}
 return ix;}
 const d=solve(B,A[enter]);if(!d)return null;let leave=-1,best=Infinity;for(let i=0;i<N;i++)if(d[i]>1e-9){const r=XB[i]/d[i];if(r<best-1e-7||(Math.abs(r-best)<1e-7&&(leave<0||ix[i]<ix[leave]))){best=r;leave=i;}}
 if(leave<0)return null;ix[leave]=enter;}
 return null;
}
  function dual(c,rows){
  function visit(start,ids){if(ids.length===N){if(!floatCandidate(rows,ids,c))return null;const mat=basis.map((_,j)=>ids.map(i=>rows[i][j]));let D=det(mat);if(!D)return null;let nums=ids.map((_,i)=>det(mat.map((r,j)=>r.map((v,k)=>k===i?c[j]:v))));if(D<0n){D=-D;nums=nums.map(x=>-x);}if(nums.some(x=>x<0n))return null;let g=nums.reduce(gcd,D);D/=g;nums=nums.map(x=>x/g);for(let i=0;i<N;i++)if(nums.reduce((s,x,j)=>s+x*BigInt(rows[ids[j]][i]),0n)!==D*BigInt(c[i]))throw Error("dual identity");return {denominator:D.toString(),weights:ids.map((k,j)=>[k,nums[j].toString()]).filter(x=>x[1]!=="0")};}
   for(let i=start;i<=rows.length-N+ids.length;i++){const ans=visit(i+1,[...ids,i]);if(ans)return ans;}return null;}const candidate=primalBasis(rows,c);if(candidate){const exact=visit(0,candidate);if(exact)return exact;}return visit(0,[]);}
 function rec(node,signs){if(node.c){return{c:node.c,yes:rec(node.yes,[...signs,node.c]),no:rec(node.no,[...signs,node.c.map(x=>-x)])};}
   const map=matrix(node.d,node.a),M=map.m,checked={};const rows=[...basis,...signs];leaves++;
   for(let k=0;k<10;k++){allRows++;let c=M.map(r=>r[k]);if(c.every(v=>v>=0)){directCols++;continue;}
   if(c.some((v,i)=>v<0&&!S.includes(i)))throw Error("outside negative");let answer=dual(S.map(j=>c[j]),rows);if(!answer)throw Error("leaf infeasible/farkas "+[plan.root,node.d,node.a,k,JSON.stringify(signs)]);checked[k]=answer;dualCount++;}
   return{donor:node.d,action:node.a,dual:checked};}
 const tree=rec(plan.tree,[]);return{root:plan.root,S,tree,matrices,statistics:{leaves,integer_duals:dualCount,nonnegative_columns:directCols,total_columns:allRows,distinct_matrices:Object.keys(matrices).length}};}


const [base,output]=process.argv.slice(2);
if(!base||!output)throw Error("Supply the original ten directory and a new output directory.");
fs.mkdirSync(output);
function read(n){return JSON.parse(fs.readFileSync(path.join(base,n),"utf8"));}
const poly=read("polytope.json"),tri=read("triangulation.json"),group=read("symmetry-cover.json");
const old=read("coverage-897.json").completed_ids;
const adds=read("symmetry-947/new-donors.json").map(row=>row.root).sort((a,b)=>a-b);
const I={P:poly.vertices,T:tri.simplices,F:read("simplex-facet-forms.json"),A:group.automorphisms};
for(const [root,dimension,budget,includeNew] of [[42,6,9500,1],[94,7,5500,0],[282,7,5500,0],[292,8,12000,0],[310,7,9500,1],[330,7,5500,0],[339,4,350,1],[370,7,5500,0],[386,4,350,1],[643,8,9500,1],[696,7,5500,0],[729,7,5500,0],[925,6,1200,0]]){
  I.donors=includeNew?[...old,...adds]:old;
  const plan=findPlan(I,root,dimension,budget);if(!plan)throw Error("Search did not produce root "+root);
  const cert=certify(I,plan),checked=replay(cert,poly,tri,group);
  fs.writeFileSync(path.join(output,"root-"+root+".json"),JSON.stringify(cert)+"\n");
  console.log(JSON.stringify(checked));
}
