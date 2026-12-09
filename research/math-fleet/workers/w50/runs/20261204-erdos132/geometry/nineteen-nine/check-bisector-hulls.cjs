'use strict';
const {signWords,supported}=require('./common-planar-bisectors.cjs');
const {starOrders}=require('./acute-spoke-order.cjs');
function grade(n){
 const pts=Array.from({length:n},(_,i)=>[2*i,2*i*i]);
 const boundary=pts.flatMap((p,i)=>{const q=pts[(i+1)%n];return [p,[(p[0]+q[0])/2,(p[1]+q[1])/2]];});
 const actual=new Set();
 function record(v){let minus=0,zero=0;v.forEach((s,i)=>{if(s<0)minus|=1<<i;if(!s)zero|=1<<i;});actual.add(minus+':'+zero);}
 for(let i=0;i<boundary.length;i++)for(let j=0;j<i;j++){const a=boundary[i],b=boundary[j];const signs=pts.map(p=>(b[0]-a[0])*(p[1]-a[1])-(b[1]-a[1])*(p[0]-a[0]));record(signs);record(signs.map(x=>-x));}
 for(let i=0;i<n;i++){const v=pts.map(([x,y])=>y-2*i*x+2*i*i);record(v);record(v.map(x=>-x));}
 record(pts.map(()=>1));record(pts.map(()=>-1));
 const words=signWords(n);if(actual.size!==words.length||words.some(([a,b])=>!actual.has(a+':'+b)))throw Error('sign census '+n);
 for(const w of words){const v=pts.map((_,j)=>w[0]>>j&1?1:w[1]>>j&1?2:4),s=supported(v,words);if(v.some((t,j)=>t!==s[j]))throw Error('support');}
 return [n,words.length];
}
function star(){
 // Seven primitive integer slopes on the same circle, all in the first quadrant.
 const pins=[[65,0],[63,16],[60,25],[56,33],[52,39],[39,52],[33,56]],p=[[0,0],...pins],known=new Map();
 for(let a=0;a<p.length;a++)for(let b=a+1;b<p.length;b++)for(let c=b+1;c<p.length;c++){
  const cross=(p[b][0]-p[a][0])*(p[c][1]-p[a][1])-(p[b][1]-p[a][1])*(p[c][0]-p[a][0]);if(cross)known.set(361*a+19*b+c,cross<0?1:0);
 }
 if(pins.some(([x,y])=>x*x+y*y!==65*65))throw Error('invalid fixture');
 const order=starOrders(0,[1,2,3,4,5,6,7],known);if(JSON.stringify(order)!=='[[1,2,3,4,5,6,7]]')throw Error('acute spokes');
 return order[0];
}
module.exports={grade,star};
if(require.main===module)console.log(JSON.stringify({signs:Array.from({length:11},(_,i)=>grade(i+3)),star:star()}));
