// Session sess-20261210-0059-a615. Diagnostic only, no external dependencies.
// Enumerate component quotients under the hypothesis neither side has a D-K5.
// Requires constant cross-fiber neighborhood counts (from DB=BD'), the same
// number of fibers on either side, and sizes at least six. See derivation.md.
const enumerate = function(minimum){
const parts=(n,k,lo)=>k===0?(n===0?[[]]:[]):Array.from({length:Math.max(0,Math.floor(n/k)-lo+1)},(_,j)=>j+lo).flatMap(j=>parts(n-j,k-1,j).map(t=>[j,...t]));
const mul=(l,r)=>l.map(a=>r[0].map((_,j)=>a.reduce((v,x,k)=>v+x*r[k][j],0)));
let result=[];
for(let len=1;len<=Math.floor(35/minimum);len++){
 let ss=parts(35,len,minimum),trials=0,count=0;
 for(let i=0;i<ss.length;i++)for(let j=i;j<ss.length;j++){
  const a=ss[i],b=ss[j];
  const choices=a.map((ai,ri)=>{let arr=[];
   function go(k,left,row){if(k===len){if(left===0)arr.push(row);return;}
   for(let x=0;x<=left;x++){let y=ai*x/b[k];if(Number.isInteger(y)&&y<=3)go(k+1,left-x,[...row,x]);}}
   go(0,3,[]);return arr;});
  if(choices.some(x=>!x.length))continue;
  const found=[];
  function put(ri,N,remaining){if(ri===len){
   if(remaining.some(r=>r))return;
   trials++;
   const T=b.map((bj,l)=>a.map((ai,k)=>N[k][l]*ai/bj));
   const sub=X=>X.map((row,k)=>row.map((v,l)=>v-(k===l?3:0)));
   const M=sub(mul(N,T)), L=sub(mul(T,N));
   const ok=(X,m)=>X.every((row,k)=>row[k]>=0&&row[k]*m[k]%2===0)&&mul(X,X).every((row,k)=>row.every((v,l)=>v===m[l]+Number(l===k)));
   if(!ok(M,a)||!ok(L,b))return;
   found.push({N,T,M,L});count++;return;
  }
  for(const row of choices[ri]){
   if(ri&&a[ri]===a[ri-1]&&row.join('')<N.at(-1).join(''))continue;
   const left=remaining.map((r,k)=>r-a[ri]*row[k]/b[k]);if(left.some(r=>r<0))continue;
   put(ri+1,[...N,row],left);
  }}
  put(0,[],b.map(()=>3));
  if(found.length)result.push({a,b,found});
 }
}
return result;};
const output = enumerate(6);
console.log(JSON.stringify(output,null,2));
