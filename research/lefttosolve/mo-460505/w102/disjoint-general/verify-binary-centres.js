// Exact arithmetic and small permutation checks only; no geometry is constructed.
const assert=(x,m)=>{if(!x)throw Error(m)};
const choose2=w=>w*(w-1)/2;
function v2power(w){let p=1;while(w%(2*p)===0)p*=2;return p;}
function matchings(n){
 const out=[];
 function visit(p,unused){
  if(!unused.length){out.push(p.slice());return;}
  const x=unused[0];
  for(let k=1;k<unused.length;k++){
   const y=unused[k];p[x]=y;p[y]=x;
   visit(p,unused.filter(i=>i!==x&&i!==y));
  }
 }
 visit(Array(n),Array.from({length:n},(_,i)=>i));return out;
}
const result={};
for(const n of [4,6]){
 const M=matchings(n);let count=0;const expected=n/2;
 for(const a of M)for(const b of M){
  if(a.some((x,i)=>x===b[i]))continue;
  count++;const c=a.map((_,i)=>a[b[i]]);
  for(let i=0;i<n;i++){
   let j=i,k=0;do{j=c[j];k++;assert(k<=n,"not a permutation");}while(j!==i);
   assert(k===expected,"wrong product cycle");
  }
 }
 assert(M.length===(n===4?3:15),"matching census");
 assert(count===(n===4?6:120),"disjoint ordered pair census");
 result["matchings"+n]={matchings:M.length,edgeDisjointOrderedPairs:count,productOrder:expected};
}
const v=2187;
let rows94=0,pass94=0;
for(let a=0;a<=Math.floor(94/3);a++)for(let z=0;z<=v2power(94)-1;z++){
 if(z&&a)continue;
 rows94++;
 if(choose2(94)-3*a<=v-94+(94/2-1)*z)pass94++;
}
assert(pass94===0,"weight 94 survived");
let rows96=0,passes96=0,positiveLines=0,minCentres=96;
for(let a=0;a<=Math.floor(2*96/3);a++)for(let z=0;z<=95;z++){
 if(a>0&&z>=4&&(a>4||z>5))continue;
 rows96++;
 if(choose2(96)-3*a<=2*(v-96)+(96/2-2)*z){
  passes96++;if(a)positiveLines++;minCentres=Math.min(minCentres,z);
 }
}
assert(passes96>0&&positiveLines===0&&minCentres===9,"weight 96 structure");
result.weight94={rows:rows94,survivors:pass94};
result.weight96={rows:rows96,survivors:passes96,survivorsWithFullLines:positiveLines,minCentres};
console.log(JSON.stringify(result));
