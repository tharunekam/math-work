// The unprotected four-label rectangle compresses to {0,1,2,3}².
// The protected case on a reserved sheet uses the literal labels ±1,±2.
function neighborhoodMinimum(labels,reserve){let lower=Infinity,count=0;for(let mask=1;mask<(1<<16);mask++){let k=0;const used=new Set;for(let i=0;i<16;i++)if(mask&(1<<i)){k++;const x=labels[i>>2],y=labels[i%4];for(const [u,v] of [[x,y],[x+1,y],[x-1,y],[x,y+1],[x,y-1]])if(!reserve||u!==0)used.add(20*(u+5)+v+5);}lower=Math.min(lower,used.size-2*k);count++;}return {lower,count};}
const compact=neighborhoodMinimum([0,1,2,3],false),protectedGrid=neighborhoodMinimum([-2,-1,1,2],true);
if(compact.lower!==0||protectedGrid.lower!==2)throw Error('four-label expansion');
console.log(JSON.stringify({compact,protectedGrid}));
