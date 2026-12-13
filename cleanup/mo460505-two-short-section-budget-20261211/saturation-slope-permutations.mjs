// Exhaustive check for the slope-permutation obstruction in PG(4,3).
// Conditional on W102's regular translation model, q=87, D=45.
const V=Array.from({length:9},(_,i)=>[Math.floor(i/3),i%3]);
const idx=(x,y)=>3*((x+3)%3)+(y+3)%3;
const plus=V.map(([x,y])=>V.map(([u,v])=>idx(x+u,y+v)));
const minus=V.map(([x,y])=>V.map(([u,v])=>idx(x-u,y-v)));
const hist=[0,0,0,0]; let all=0;
const cls=h=>{
  const singles=[], doubles=[];
  for(let i=0;i<9;i++){if(h[i]===1)singles.push(i);else if(h[i]===2)doubles.push(i);else if(h[i]!==0)return -1;}
  if(singles.length!==3||doubles.length!==3)return -1;
  return V[0].every((_,k)=>singles.reduce((s,i)=>s+V[i][k],0)%3===0)?1:0;
};
function visit(p,mask){
 if(p.length===9){
  all++;const c=Array(9).fill(0),b=Array(9).fill(0);
  for(let i=0;i<9;i++){c[plus[i][p[i]]]++;b[minus[i][p[i]]]++;}
  const x=cls(c),y=cls(b);if(x>=0&&y>=0)hist[2*x+y]++;
  return;
 }
 for(let j=0;j<9;j++)if(!(mask&(1<<j)))visit([...p,j],mask|(1<<j));
}
visit([],0);
if(all!==362880||hist.join(",")!=="15552,0,0,6480")throw Error("unexpected slope histogram");
console.log(JSON.stringify({all,hist,order:["neither collinear","B only","C only","both collinear"]}));
