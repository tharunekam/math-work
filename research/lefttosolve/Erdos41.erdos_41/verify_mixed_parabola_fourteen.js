"use strict";
// Checks the complete rank-parity relations for the fourteen-site prefixes.
function mixedRows(a){
 let cols=[[],[]];a.forEach((x,i)=>cols[i%2].push(i));
 const groups=new Map(),rel=[];
 for(const [j,x] of cols[0].entries())for(const y of cols[0].slice(j))
 for(const [j,z] of cols[1].entries())for(const w of cols[1].slice(j)){
   const t=[x,y,z,w],s=t.reduce((h,i)=>h+a[i],0),u=groups.get(s);
   if(u){const v=Array(a.length).fill(0);t.forEach(i=>v[i]++);u.forEach(i=>v[i]--);rel.push(v);}else groups.set(s,t);
 }
 return rel;
}
function pivotRows(rows,p){
 const n=rows[0]?.length||0, basis=[], selected=[];
 for(let i=0;i<rows.length;i++){
   const r=rows[i].map(v=>(v+p)%p);
   for(let k=0;k<n;k++)if(r[k]){
     const s=basis[k];if(s){const f=r[k];for(let j=k;j<n;j++)r[j]=(r[j]-s[j]*f+p*p)%p;}
     else {let u=1;while(u*r[k]%p!==1)u++;for(let j=k;j<n;j++)r[j]=r[j]*u%p;basis[k]=r;selected.push(i);break;}
   }
 }return selected;
}
function det(M){
 let a=M.map(r=>r.map(BigInt)),prev=1n,sgn=1n,n=a.length;
 if(!n)return 1n;
 for(let k=0;k<n-1;k++){
   let i=k;while(i<n&&a[i][k]===0n)i++;if(i===n)return 0n;
   if(i!==k){[a[k],a[i]]=[a[i],a[k]];sgn=-sgn}
   const pv=a[k][k];for(let i=k+1;i<n;i++)for(let j=k+1;j<n;j++)a[i][j]=(a[i][j]*pv-a[i][k]*a[k][j])/prev;
   prev=pv;
 }return sgn*a[n-1][n-1];
}
function check(ledgers){
  function gcd(a,b){return b===0n?(a<0n?-a:a):gcd(b,a%b)}
  const results=[];
  for(const item of ledgers.cases){
    const row=item.row.slice(0,14),rels=mixedRows(row);
    const siteGcd=row.reduce((s,a,i)=>gcd(s,BigInt(a-row[i%2])),0n);
    if(siteGcd!==1n)throw new Error("nonprimitive physical direction");
    const chosen=pivotRows(rels,101);
    if(chosen.length!==11)throw new Error("wrong mixed linear rank");
    const linearDet=det(chosen.map(i=>rels[i].slice(3)));
    if(gcd(linearDet,0n)!==BigInt(row[2]-row[0]))throw new Error("incomplete integral mixed lattice");
    const v=rels.map(r=>{
      const off=r.reduce((s,c,i)=>s+(i%2?BigInt(c*row[i]):0n),0n);
      const sq=r.reduce((s,c,i)=>s+BigInt(c)*BigInt(row[i])**2n,0n);
      if(sq%2n)throw new Error("odd square discrepancy");
      return [off,sq/2n];
    });
    let lattice=0n;
    for(let i=0;i<v.length;i++)for(let j=0;j<i;j++)
      lattice=gcd(lattice,v[i][0]*v[j][1]-v[i][1]*v[j][0]);
    if(lattice!==1n)throw new Error("missing quadratic relation");
    const classes=[0,0,0,0];
    for(let j=0;j<row.length;j++)classes[2*(j%2)+(row[j]%2)]++;
    const sums=new Set();
    for(let i=0;i<14;i++)for(let j=i;j<14;j++)for(let k=j;k<14;k++)sums.add(row[i]+row[j]+row[k]);
    if(sums.size!==560)throw new Error("input is not B3");
    results.push({originalWitnessRank:item.row.length,row,unorderedTripleSums:sums.size,
      distinctMixedComparisonsToFiberAnchors:rels.length,chosenLinearRelations:chosen,
      projectedLinearDeterminant:String(linearDet),primitiveQuadraticMinorGcd:String(lattice),
      reducedClassSizes:classes,forcedInseparablePairs:classes.reduce((s,l)=>s+l*(l-1)/2,0)});
  }
  return results;
}
if(typeof require!=="undefined"&&require.main===module)
  console.log(JSON.stringify(check(require("./receipts/physical-four-relation-lattices.json")),null,2));
