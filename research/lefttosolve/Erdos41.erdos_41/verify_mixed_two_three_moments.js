'use strict';
function audit(p){
 const square=new Set(Array.from({length:p},(_,i)=>i*i%p));
 const rows=[];
 for(const [w,u] of [[2,3],[3,2]]){
  const moments=new Set();
  for(let i=0;i<p;i++)for(let j=i;j<p;j++)for(let k=0;k<p;k++){
   let a=i,b=j,c=k,ans=0;
   for(let n=0;n<4;n++){ans=ans*p+(w*a+w*b+u*c)%p;a=a*i%p;b=b*j%p;c=c*k%p}
   if(moments.has(ans))throw Error('weighted collision at '+p);
   moments.add(ans);
  }
  rows.push({equal_weight:w,other_weight:u,assignments:moments.size});
 }
 return {p,character21:square.has(21%p)?1:-1,character6:square.has(6%p)?1:-1,rows};
}
if(typeof module!=='undefined'){module.exports={audit};if(require.main===module)console.log(JSON.stringify([11,31,61].map(audit),null,2))}
