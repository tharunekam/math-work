"use strict";
function audit(){
 const check=(c,msg)=>{if(!c)throw new Error(msg)};
 const gcd=(a,b)=>{a=Math.abs(a);b=Math.abs(b);while(b){let t=a%b;a=b;b=t}return a};
 const direction=(a,b)=>{if(!a&&!b)return "0,0";let d=gcd(a,b);a/=d;b/=d;if(a<0||(!a&&b<0)){a=-a;b=-b}return `${a},${b}`};
 const dot=(u,v)=>u[0]*v[2]+u[1]*v[3]+u[2]*v[0]+u[3]*v[1];
 const vec=[];for(let x=-2;x<=2;x++)for(let y=-2;y<=2;y++)for(let p=-2;p<=2;p++)for(let q=-2;q<=2;q++){let z=[x,y,p,q];if(dot(z,z)===0)vec.push(z)}
 let projectionPairs=0,nonzeroProjectionPairs=0,negativeProportionalPairs=0;
 for(let u of vec)for(let v of vec)if(direction(u[2],u[3])===direction(v[2],v[3])){check(dot(u,v)===0,"projection lemma");projectionPairs++;if(u[2]||u[3]){nonzeroProjectionPairs++;if(u[2]*v[2]+u[3]*v[3]<0)negativeProportionalPairs++}}
 const choose2=n=>{let p=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)p.push([i,j]);return p};
 const inter=(u,v)=>(u[0]===v[0]||u[0]===v[1]?1:0)+(u[1]===v[0]||u[1]===v[1]?1:0);
 let labelDirectionChecks=0;
 for(let pair of choose2(9)){let i=inter(pair,[0,1]),j=inter(pair,[2,3]),dirs=new Set(["0,0"]);
  let A=i===0?[-1,0]:i===1?[0,1]:[1,2],B=j===0?[-1,0]:j===1?[0,1]:[1,2];for(let a of A)for(let b of B)dirs.add(direction(a,b));
  check(dirs.size<=4,"label-direction count");labelDirectionChecks++;
 }
 // Exhaust local bases up to permutation of coordinates: all pairs of
 // balanced columns with positive mass <=2 and no zero row or positive
 // proportional rows. Generate the first column in canonical sorted form
 // and all possible second columns, avoiding redundant first permutations.
 let localBases=0,sixSupports=0,localBasesBySupport={};
 function columns(s){let out=[];function go(arr,p,n){if(p>2||n>2)return;if(arr.length===s){if(p===n&&p>0)out.push(arr);return}for(let x of [-1,0,1,2])go([...arr,x],p+Math.max(x,0),n+Math.max(-x,0))}go([],0,0);return out}
 for(let s=2;s<=8;s++){let cols=columns(s),firsts=cols.filter(f=>f.every((x,i)=>!i||f[i-1]<=x));for(let f of firsts)for(let g of cols){let rs=f.map((x,i)=>[x,g[i]]);if(rs.some(r=>r[0]===0&&r[1]===0))continue;
  let posprop=false;for(let i=0;i<s;i++)for(let j=i+1;j<s;j++)if(rs[i][0]*rs[j][1]===rs[i][1]*rs[j][0]&&rs[i][0]*rs[j][0]+rs[i][1]*rs[j][1]>0)posprop=true;
  if(posprop)continue;
  check(s<=6,"local basis support");localBases++;localBasesBySupport[s]=(localBasesBySupport[s]||0)+1;
  if(s===6){check(rs.every(r=>rs.some(t=>r[0]===-t[0]&&r[1]===-t[1])),"six-support opposite rows");sixSupports++}
 }}
 let tripleBudgetChecks=0,tripleBudgetTight=0;
 for(let a=2;a<=150;a++)for(let m=1;m<a;m++)for(let n=0;n<=2*a;n++){let t=m*Math.max(0,a-n)+n*Math.max(0,a-m);check(t>=a,"triple budget");tripleBudgetChecks++;if(t===a)tripleBudgetTight++}
 const types=[[1,0,0,0],[0,1,0,0],[-1,-1,0,0],[0,0,1,-1],[0,0,0,1],[0,0,-1,0],[0,-1,1,0],[1,1,-1,1],[-1,0,0,-1]];
 const typeGram=types.map(u=>types.map(v=>dot(u,v)));
 function determinant(A){if(A.length===1)return A[0][0];return A[0].reduce((v,x,j)=>v+(j%2?-1:1)*x*determinant(A.slice(1).map(r=>r.filter((_,k)=>k!==j))),0)}
 const basis=[0,1,3,4];check(determinant(basis.map(i=>basis.map(j=>typeGram[i][j])))===1,"rank four principal minor");
 for(let i=0;i<9;i++)for(let j=0;j<9;j++){check([-1,0,1].includes(typeGram[i][j]),"entry alphabet");check((typeGram[i][j]>0)===(i!==j&&i%3===j%3),"positive label source");}
 const triples=[[0,1,2],[3,4,5],[6,7,8],[0,4,8],[1,5,6],[2,3,7]];
 const family=[];let totalHighTriples=0,fullLabelPairs=0,fullLeavePairs=0,projectionControlChecks=0,privateColumnControls=0;
 for(let n of [3,5,7,11,15,25,33]){
  let a=2*n-1,D=4*n-1,M=D+1,C=a*D-1,H=a*D,Z=9*n;
  let labels=[];for(let t=0;t<9;t++)for(let c=0;c<n;c++)labels.push([t%3,3+Math.floor(t/3)*n+c]);
  // Complete R to degree D-2 by taking all edges except the 2-factor
  // consisting of the center triangle and a cycle on all noncenters.
  let edgeKey=(i,j)=>`${Math.min(i,j)},${Math.max(i,j)}`;
  let forbidden=new Set(["0,1","0,2","1,2"]);
  for(let i=3;i<M;i++)forbidden.add(edgeKey(i,i+1===M?3:i+1));
  let existing=new Set(labels.map(([i,j])=>edgeKey(i,j)));
  check(existing.size===Z&&[...existing].every(k=>!forbidden.has(k)),"initial labels");
  for(let i=0;i<M;i++)for(let j=i+1;j<M;j++){let k=edgeKey(i,j);if(!forbidden.has(k)&&!existing.has(k)){labels.push([i,j]);existing.add(k)}}
  check(labels.length===C,"full low size");
  const deg=Array(M).fill(0);labels.forEach(([i,j])=>{deg[i]++;deg[j]++});check(deg.every(x=>x===D-2),"exact R row sums");
  fullLabelPairs+=labels.length;
  const e=(i,j)=>i<Z&&j<Z?typeGram[Math.floor(i/n)][Math.floor(j/n)]:0;
  let eRows=Array(Z).fill(0),pos=Array(Z).fill(0),ldeg=Array(C).fill(0);
  for(let i=0;i<C;i++)for(let j=i+1;j<C;j++){let ee=e(i,j),l=inter(labels[i],labels[j])-ee;check(l===0||l===1,"binary full leave");ldeg[i]+=l;ldeg[j]+=l;if(i<Z&&j<Z){eRows[i]+=ee;eRows[j]+=ee;if(ee>0){pos[i]++;pos[j]++}}fullLeavePairs++}
  check(ldeg.every(x=>x===2*(D-3)),"full leave row sums");check(eRows.every(x=>x===0)&&pos.every(x=>x===2*n&&x>=a),"row balance and positives");
  let high=[],used=new Set(),columnDegrees=Array(Z).fill(0);
  for(let idx=0;idx<triples.length;idx++){let [u,v,w]=triples[idx];for(let x=0;x<n;x++)for(let y=0;y<n;y++){if(idx<3&&x===y)continue;let z=((x+y)*((n+1)/2))%n;let T=[u*n+x,v*n+y,w*n+z];high.push(T);for(let i of T)columnDegrees[i]++;
    for(let i=0;i<3;i++)for(let j=i+1;j<3;j++){let k=edgeKey(T[i],T[j]);check(!used.has(k),"unique common high row");used.add(k);check(e(T[i],T[j])===0&&inter(labels[T[i]],labels[T[j]])===0,"disjoint zero block")}
    for(let t=0;t<9;t++)check(T.reduce((v,i)=>v+e(i,t*n),0)===0,"XE=0");
    // Every triple member has a unit private column.
    for(let i of T){let candidates=Array.from({length:9},(_,t)=>t*n).filter(j=>e(i,j)===1&&T.every(k=>k===i||e(k,j)<=0));check(candidates.length>0,"private column");privateColumnControls++}
  }}
  check(columnDegrees.every(x=>x===a)&&high.length===3*n*a&&high.length<=H,"partial X column degrees");
  let heavy=Array(M).fill(0);for(let i=0;i<Z;i++)for(let l of labels[i])heavy[l]++;
  let hs=heavy.map((c,i)=>c>24?i:-1).filter(i=>i>=0);
  let common=new Set(labels[high[0][0]].concat(labels[high[0][1]],labels[high[0][2]]));
  // Cover and projective zero-block checks need only the nine type
  // projections, but check all distinct high label-cover instances.
  for(let T of high){
    let B=new Set(T.flatMap(i=>labels[i]));common=new Set([...common].filter(x=>B.has(x)));
    check(labels.slice(0,Z).every(p=>p.some(l=>B.has(l))),"global six-label cover");
    check(hs.every(l=>B.has(l)),"heavy label containment");
  }
  for(let [u,v,w] of triples){
    let projections=types.map((_,t)=>[typeGram[u][t],typeGram[v][t],typeGram[w][t]]);
    for(let t=0;t<9;t++)for(let q=0;q<9;q++)if(direction(projections[t][0],projections[t][1])===direction(projections[q][0],projections[q][1])){check(typeGram[t][q]===0,"zero projective class");projectionControlChecks++}
  }
  check(common.size===3&&[0,1,2].every(x=>common.has(x)),"common cover centers");
  if(n>=9)check(hs.length===3&&hs.every(x=>x<3),"three heavy centers");
  totalHighTriples+=high.length;
  family.push({n,D,a,C,H,support:Z,partialHighRows:high.length,exactRRowDegree:D-2,exactLeaveDegree:2*(D-3),heavyLabelCount:hs.length,commonCoverSize:common.size});
 }
 return {nullVectors:vec.length,projectionPairs,nonzeroProjectionPairs,negativeProportionalPairs,labelDirectionChecks,localBases,localBasesBySupport,sixSupports,tripleBudgetChecks,tripleBudgetTight,partialFamily:family,totalHighTriples,fullLabelPairs,fullLeavePairs,projectionControlChecks,privateColumnControls,scope:"Exact partial incidence models, including complete R and C-C leave degrees; not full original graphs.",passed:true};
}
console.log(JSON.stringify(audit(),null,2));
