// Restricted-growth strings enumerate all identifications of the six edge labels.
const gram=(a,b,c,d,e,f)=>(2*a)*(2*b)*(2*c)+2*(a+b-d)*(a+c-e)*(b+c-f)-(2*a)*(b+c-f)**2-(2*b)*(a+c-e)**2-(2*c)*(a+b-d)**2;
const byColors=Array(7).fill(0), pattern=Array(6).fill(0);
function enumerate(k,max){
  if(k===6){
    const allOne=Array(max+1).fill(1);
    if(gram(...pattern.map(i=>allOne[i]))!==4)throw Error('zero witness');
    byColors[max+1]++;
    return;
  }
  for(let c=0;c<=max+1;c++){pattern[k]=c;enumerate(k+1,Math.max(max,c));}
}
enumerate(1,0);
const pts=[];
for(let x=-2;x<=2;x++)for(let y=-2;y<=2;y++)pts.push([x,y]);
const sq=(p,q)=>(p[0]-q[0])**2+(p[1]-q[1])**2;
let quadruples=0,maxDistinct=0,minDistinct=6;
for(let a=0;a<pts.length;a++)for(let b=0;b<a;b++)for(let c=0;c<b;c++)for(let d=0;d<c;d++){
  const [i,j,k,l]=[pts[a],pts[b],pts[c],pts[d]];
  const sig=[sq(i,j),sq(i,k),sq(i,l),sq(j,k),sq(j,l),sq(k,l)];
  if(gram(...sig)!==0)throw Error('planar Gram determinant');
  const distinct=new Set(sig).size;minDistinct=Math.min(minDistinct,distinct);maxDistinct=Math.max(maxDistinct,distinct);
  quadruples++;
}
const result={partitions:byColors.reduce((s,n)=>s+n,0),byColors,quadruples,minDistinct,maxDistinct,failures:0};
console.log(JSON.stringify(result,null,2));
