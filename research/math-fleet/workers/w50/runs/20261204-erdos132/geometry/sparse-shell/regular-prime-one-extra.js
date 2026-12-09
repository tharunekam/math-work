'use strict';
const {field}=require('./pin-number-field.js');
function cosinePolynomial(s){
 const add=(a,b)=>Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]||0)+(b[i]||0));
 const a=[[2],[0,1]];for(let j=2;j<=s;j++)a.push(add([0,...a[j-1]],a[j-2].map(x=>-x)));
 return a.slice(1).reduce(add,[1]);
}
function run(n){
 if(n<7||n%2===0||Array.from({length:Math.floor(Math.sqrt(n))-1},(_,i)=>i+2).some(q=>n%q===0))throw Error('odd prime at least seven required');
 const s=(n-1)/2,poly=cosinePolynomial(s),F=field(poly.map(String)),{r,add,sub,mul,div,sq,eq}=F,T=[r(2),r([0,1])];for(let j=2;j<=s;j++)T.push(sub(mul(T[1],T[j-1]),T[j-2]));
 const results=[];
 for(let omitted=0;omitted<=s;omitted++)for(const order of [1,-1]){const js=[],ks=[];for(let j=0;j<=s;j++)if(j!==omitted)js.push(j);
  for(let k=1;k<=s;k++)ks.push(order===1?k:s+1-k);
  const rho=div(sub(T[ks[1]],T[ks[0]]),sub(T[js[1]],T[js[0]]));
  const obstruction=js.findIndex((j,u)=>!eq(sub(add(r(1),sq(rho)),mul(rho,T[j])),sub(r(2),T[ks[u]])));
  results.push({omitted,order,obstruction,root:obstruction<0?rho.map(String):null});
 }return {n,poly,results};
}
module.exports={run};if(require.main===module)console.log(JSON.stringify(run(Number(process.argv[2]))));
