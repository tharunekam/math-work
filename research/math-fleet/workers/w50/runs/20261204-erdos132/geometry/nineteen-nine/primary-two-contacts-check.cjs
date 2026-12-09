'use strict';
function run(){
 const points=[];
 for(let x=0;x<5;x++)for(let y=0;y<5;y++)points.push([x,y]);
 const distances=points.map(([x,y])=>points.map(([a,b])=>(x-a)**2+(y-b)**2));
 const rows=[];
 for(let size=4;size<=8;size++){
  const row={size,configurations:0,strictRatio:0,checkedOutsiders:0,violations:0,maximumContacts:0};
  function grade(sites){
   row.configurations++;
   let D=0,L=0;
   for(let a=0;a<size;a++)for(let b=a+1;b<size;b++){
    const value=distances[sites[a]][sites[b]];
    if(value>D){L=D;D=value;}else if(value<D&&value>L)L=value;
   }
   if(D>=3*L)return;
   row.strictRatio++;
   let active=0;
   const penultimate=Array(size).fill(0);
   for(let a=0;a<size;a++)for(let b=a+1;b<size;b++){
    const value=distances[sites[a]][sites[b]];
    if(value===D)active|=(1<<a)|(1<<b);
    if(value===L){penultimate[a]|=1<<b;penultimate[b]|=1<<a;}
   }
   for(let u=0;u<size;u++)if(!(active&(1<<u))){
    row.checkedOutsiders++;
    let count=0;
    for(let mask=penultimate[u]&active;mask;mask&=mask-1)count++;
    row.maximumContacts=Math.max(row.maximumContacts,count);
    if(count>=3){row.violations++;throw Error('counterexample '+JSON.stringify({sites,D,L,u,count}));}
   }
  }
  function choose(sites,next){
   if(sites.length===size){grade(sites);return;}
   for(let p=next;p<=points.length-size+sites.length;p++)choose([...sites,p],p+1);
  }
  choose([],0);rows.push(row);
 }
 return {coordinateGrid:'{0,1,2,3,4}^2',comparison:'squared diameter < 3 * squared penultimate distance',rows,
  equalityExample:{sites:4,squaredDiameter:3,squaredPenultimate:1,outsiderContacts:3},passed:true};
}
module.exports={run};
if(require.main===module)console.log(JSON.stringify(run()));
