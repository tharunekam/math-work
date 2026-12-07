// Choose any subset of the bounded label interval. A height skyline is complete
// since the tile covering its leftmost lowest cell must start at that cell.
// Reflect a solution to put its smallest corner tile in the lower-left,
// then transpose about the diagonal to make that corner wider than tall.
function anyOblong(side,low,high,budget,seed=0){
 let visits=0,cut=false,tight=0; const cols=new Uint16Array(side),used=new Uint8Array(high+1),trail=[];const salt=(x)=>{x=Math.imul(x^x>>>16,0x7feb352d);x=Math.imul(x^x>>>15,0x846ca68b);return (x^x>>>16)>>>0;};
 function dfs(){
  if(++visits>budget){cut=true;return false;}let y=side,x=0;
  for(let i=0;i<side;i++)if(cols[i]<y){y=cols[i];x=i;}
  if(y===side)return true;let e=x+1;while(e<side&&cols[e]===y)e++;
  const gap=e-x,cap=side-y;if(gap<low||cap<low){tight++;return false;}
  const ranked=[];for(let k=low;k<=high&&k<=gap&&k<=cap;k++){if(used[k])continue;
   for(let d=0;d<=1;d++){let w=k+d,h=k+1-d;if(!trail.length&&d===0)continue;
   if(w>gap||h>cap||gap!==w&&gap-w<low||cap!==h&&cap-h<low)continue;
   if(trail.length&&k<=trail[0][0]&&((x===0||x+w===side)&&(y===0||y+h===side)))continue;
   let score=(w===gap?8:0)+(h===cap?5:0);for(const j of [x-1,x+w])if(j>=0&&j<side&&cols[j]===y+h)score+=3;
   ranked.push([k,w,h,score,salt(k*7919+w*31+seed*982451653+x*71+y*5881)]);
  }}
  ranked.sort((a,b)=>b[3]-a[3]||(seed? a[4]-b[4]:b[0]-a[0]));
  for(const[k,w,h]of ranked){used[k]=1;for(let j=x;j<x+w;j++)cols[j]+=h;trail.push([k,x,y,w,h]);
    if(dfs())return true;trail.pop();for(let j=x;j<x+w;j++)cols[j]-=h;used[k]=0;if(cut)return false;}
  return false;
 }const found=dfs();return {side,low,high,budget,seed,status:found?'witness':cut?'partial':'excluded',visits,tight,tiles:found?trail:[]};
}
const [low,high,start,end,budget,seed=0]=process.argv.slice(2).map(Number);
if(!Number.isInteger(start)||!Number.isInteger(end)||!Number.isInteger(budget))throw Error('usage: node high_minimum_oblong_geometry.mjs low high first-even-side last budget [seed]');
for(let side=start;side<=end;side+=2)console.log(JSON.stringify(anyOblong(side,low,high,budget,seed)));
