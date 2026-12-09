'use strict';
const {trapezoidProductOrder,trapezoidProductGram}=require('./diameter-trapezoid-products.cjs');
const {graphOrbits}=require('./diameter-blocks.cjs');
function run(inspectExtra=null){
 const regular=[];
 function inspect(n,K,edges,dom,label){
  if(!trapezoidProductOrder(n,edges,K)(dom)||!trapezoidProductGram(n,edges,K)(dom))throw Error('physical fixture rejected '+label);
  if(inspectExtra)inspectExtra(n,K,edges,dom,label);
 }
 for(const n of [4,5,6,7,8,9,10,11,12,13,15,17]){
  const K=Math.floor(n/2),dom=[],edges=[];
  for(let a=0;a<n;a++)for(let b=a+1;b<n;b++){const rank=Math.min(b-a,n-b+a)-1;dom.push(1<<rank);if(rank===K-1)edges.push([a,b]);}
  inspect(n,K,edges,dom,'regular '+n);regular.push({kind:'regular polygon',n,colors:K});
 }
 let integerTrapezoids=0;
 for(let a=1;a<=8;a++)for(let b=1;b<=8;b++)for(let h=1;h<=8;h++){
  const points=[[-a,h],[-b,0],[b,0],[a,h]],D=(a+b)**2+h*h;
  if(D<4*a*a||D<4*b*b)continue;
  const squares=[];
  for(let i=0;i<4;i++)for(let j=i+1;j<4;j++)squares.push((points[i][0]-points[j][0])**2+(points[i][1]-points[j][1])**2);
  const labels=[...new Set(squares)].sort((x,y)=>x-y),edges=[];let at=0;
  for(let i=0;i<4;i++)for(let j=i+1;j<4;j++)if(squares[at++]===D)edges.push([i,j]);
  inspect(4,labels.length,edges,squares.map(v=>1<<labels.indexOf(v)),'integer trapezoid '+[a,b,h]);integerTrapezoids++;
 }
 const exactTwelvePinWord='235688653200235688653013478764023688860146787035688134670134023010';
 inspect(12,9,graphOrbits(12,9,11)[748],[...exactTwelvePinWord].map(v=>1<<+v),'exact heptagon-derived twelve-pin host');
 return {regular,integerTrapezoids,exactTwelvePinWord,passed:true};
}
module.exports={run};
if(require.main===module)console.log(JSON.stringify(run()));
