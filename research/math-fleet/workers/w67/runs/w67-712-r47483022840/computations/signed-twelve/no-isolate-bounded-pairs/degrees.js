function enumerateDegreePlacements129() {
 const rows=[],counts=Array(7).fill(0),h=Array(7).fill(0);
 function mark(d,left){
   if(d===6){if(left===0)rows.push({counts:counts.slice(),doubles:h.slice()});return;}
   for(let j=0;j<=Math.min(left,counts[d]);j++){h[d]=j;mark(d+1,left-j);}
 }
 function degree(d,remaining,forks){
   if(d===7){if(remaining===0&&forks===0)mark(1,3);return;}
   const cost=d*(d-1)/2;
   for(let j=0;j<=remaining&&j*cost<=forks;j++){counts[d]=j;degree(d+1,remaining-j,forks-j*cost);}
 }
 degree(1,12,86);return rows;
}
function options129(counts,d,h) {
 const n=12,goal=24-2*h-d*(d-1)/2,arr=Array(7).fill(0),out=[];
 const minIn=h===1?3:Math.min(4,11-d-4);
 function visit(k,nIn,weight){
   if(k===7){if(weight===goal&&nIn>=minIn&&nIn+d<=11)out.push(arr.slice());return;}
   const max=Math.min(counts[k]-Number(k===d),11-d-nIn);
   for(let a=0;a<=max&&weight+a*(k-1)<=goal;a++){arr[k]=a;visit(k+1,nIn+a,weight+a*(k-1));}
 }
 visit(1,0,0);return out;
}
module.exports={enumerateDegreePlacements129,options129};