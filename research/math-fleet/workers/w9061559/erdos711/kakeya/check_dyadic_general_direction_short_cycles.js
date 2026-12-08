"use strict";
function audit(){
 const out={arithmeticFamilies:0,cyclicFamilies:0,genericFamilies:0,splitGraphs:0,overlapChecks:0,paths:0,returnPaths:0,orderedPairs:0,sameMiddle:0,bothSites:0,crossFirst:0,crossLast:0,crossDifferentClones:0,sameFirst:0,sameLast:0,fourDistinct:0,triangles:0,quadrangles:0,failures:0};
 const ck=(x,m)=>{if(!x)throw Error(m)};
 const gcd=(a,b)=>b?gcd(b,a%b):a;
 const tau=d=>{let t=0;for(let a=1;a<=d;a++)if(d%a===0)t++;return t};
 let seed=711906;const rand=()=>{seed=(Math.imul(1664525,seed)+1013904223)>>>0;return seed};
 function check(raw,cap,dirs=null,X=null,modulus=null){
  let rows=raw.map(r=>r.map(x=>String(x))),m=rows.length,k=rows[0].length;
  const sites=new Map(),common=Array.from({length:m},()=>Array.from({length:m},()=>[]));
  for(let r=0;r<m;r++){ck(rows[r].length===k&&new Set(rows[r]).size===k,"row size");for(let x of rows[r]){if(!sites.has(x))sites.set(x,[]);sites.get(x).push(r)}}
  for(let [x,rs] of sites)for(let p of rs)for(let q of rs)if(p!==q)common[p][q].push(x);
  let A=0,U=0;
  for(let p=0;p<m;p++){
   let a=0,u=0;for(let q=0;q<m;q++)if(q!==p){
    const c=common[p][q].length;a+=Math.max(0,c-1);u+=c*(c-1);
    if(dirs){ck((Math.max(0,c-1))*Math.max(dirs[p],dirs[q])<=(k-1)*gcd(dirs[p],dirs[q]),"arithmetic spacing");out.overlapChecks++;}
   }A=Math.max(A,a);U=Math.max(U,u);
  }
  if(dirs){let t=Math.max(...dirs.map(tau));ck(A<=2*k*t&&U<=8*k*k*t,"divisor sums");out.overlapChecks+=2;out.arithmeticFamilies++;if(modulus)out.cyclicFamilies++}else out.genericFamilies++;
  const clones=[],cloneRows=rows.map(()=>[]);
  for(let [x,rs] of sites)for(let i=0;i<rs.length;i+=cap){let id=clones.length,group=rs.slice(i,i+cap);clones.push({x,rs:group});for(let r of group)cloneRows[r].push(id)}
  if(clones.length>sites.size)out.splitGraphs++;
  let all=0,returns=0,paths=new Map();
  for(let r=0;r<m;r++)for(let a of cloneRows[r])for(let b of cloneRows[r])if(a!==b)for(let p of clones[a].rs)if(p!==r)for(let q of clones[b].rs)if(q!==r){
   all++;if(p===q){returns++;continue}
   let key=p*m+q;if(!paths.has(key))paths.set(key,[]);paths.get(key).push({p,r,q,a,b,x:clones[a].x,y:clones[b].x})
  }
  let S=clones.reduce((v,c)=>v+c.rs.length*(c.rs.length-1),0);
  let formula=cloneRows.reduce((v,row)=>v+row.reduce((s,i)=>s+clones[i].rs.length-1,0)**2,0)-clones.reduce((v,c)=>v+c.rs.length*(c.rs.length-1)**2,0);
  ck(all===formula && returns<=m*U,"path identity or returns");out.paths+=all;out.returnPaths+=returns;
  // Independently enumerate original cycles, canonicalized by minimum row and reversal.
  function cycles(len){
   let count=0;
   function sitesFor(seq,idx,used){
    if(idx===len){count++;return}
    for(let x of common[seq[idx]][seq[(idx+1)%len]])if(!used.has(x)){used.add(x);sitesFor(seq,idx+1,used);used.delete(x)}
   }
   function rec(seq){
    if(seq.length===len){if(seq[1]<seq[len-1]&&common[seq[len-1]][seq[0]].length)sitesFor(seq,0,new Set());return}
    for(let r=seq[0]+1;r<m;r++)if(!seq.includes(r)&&common[seq[seq.length-1]][r].length)rec([...seq,r])
   }
   for(let p=0;p<m;p++)rec([p]);return count;
  }
  let T=cycles(3),Q=cycles(4);out.triangles+=T;out.quadrangles+=Q;
  const n={sameMiddle:0,bothSites:0,crossFirst:0,crossLast:0,crossDifferentClones:0,sameFirst:0,sameLast:0,fourDistinct:0};
  let P=0;
  for(let arr of paths.values())for(let i=0;i<arr.length;i++)for(let j=0;j<arr.length;j++)if(i!==j){
   P++;const a=arr[i],b=arr[j];
   if(a.r===b.r)n.sameMiddle++;
   else if(a.x===b.x&&a.y===b.y)n.bothSites++;
   else if(a.x===b.y){n.crossFirst++;if(a.a!==b.b)n.crossDifferentClones++}
   else if(a.y===b.x){n.crossLast++;if(a.b!==b.a)n.crossDifferentClones++}
   else if(a.x===b.x)n.sameFirst++;
   else if(a.y===b.y)n.sameLast++;
   else n.fourDistinct++;
  }
  ck(n.sameMiddle<=m*(2*k*cap*U+U*U),"same-middle bound");
  ck(n.bothSites<=m*U*cap*cap,"both-sites bound");
  ck(n.crossFirst<=m*U*cap*A&&n.crossLast<=m*U*cap*A,"cross bounds");
  ck(n.sameFirst+n.sameLast<=12*cap*T,"triangle bound");
  ck(n.fourDistinct<=8*Q,"quadrangle bound");
  ck(P<=8*Q+12*cap*T+m*(2*k*cap*U+U*U+U*cap*cap+2*U*cap*A),"total bound");
  ck(m*m*(P+all-returns)>=(all-returns)**2,"Cauchy");
  out.orderedPairs+=P;for(let key of Object.keys(n))out[key]+=n[key];
 }
 for(let X of [10,12,16,20,24,30])for(let k of [2,3,4,5,8,10])for(let z=0;z<8;z++){
  let dirs=Array.from({length:X-Math.floor(X/2)},(_,j)=>Math.floor(X/2)+1+j).filter(()=>rand()%4!==0).slice(0,10);
  if(dirs.length<2)continue;
  let shifts=dirs.map((d,i)=>z===0?0:z===1?-(i%3)*d:z===2?(i%3)*d:Number(rand()%31)-15);
  let row=dirs.map((d,i)=>Array.from({length:k},(_,t)=>shifts[i]+t*d));
  let cap=2+rand()%4;check(row,cap,dirs,X);
  let M=2*(k-1)*X+1+rand()%17;let modular=row.map(r=>r.map(x=>(x%M+M)%M));check(modular,cap,dirs,X,M);
 }
 check([[0,1,5],[0,2,6],[0,2,7],[0,1,8]],2);
 for(let z=0;z<160;z++){
  let k=3+rand()%3,m=4+rand()%5,s=k+3+rand()%4,rows=[];
  for(let r=0;r<m;r++){let row=new Set();while(row.size<k)row.add(rand()%s);rows.push([...row])}
  check(rows,2+rand()%4);
 }
 ck(out.sameMiddle>0&&out.bothSites>0&&out.crossFirst>0&&out.crossLast>0&&out.crossDifferentClones>0&&out.sameFirst>0&&out.sameLast>0&&out.fourDistinct>0,"all degeneracy controls");
 return out;
}
console.log(JSON.stringify(audit(),null,2));
