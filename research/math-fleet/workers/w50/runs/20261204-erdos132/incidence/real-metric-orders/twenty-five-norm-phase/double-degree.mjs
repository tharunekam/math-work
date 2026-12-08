// F25 = F5[j]/(j^2+2). Vertex 25 is the second endpoint at digit zero.
const mod = x => (x % 5 + 5) % 5;
const V = Array.from({length:25}, (_,i)=>i);
const pack = (x,y) => mod(x)+5*mod(y);
const sub = (a,b) => pack(a%5-b%5, Math.floor(a/5)-Math.floor(b/5));
const dot = (a,b) => mod((a%5)*(b%5)+2*Math.floor(a/5)*Math.floor(b/5));
const b = i => 2**i;
const norms = V.map(x=>V.map(y=>dot(sub(x,y),sub(x,y))));
const degree=(T,x,h)=>T.filter(y=>norms[x][y]===h).length;
const counts=Array(12).fill(0),examples={};
function census(T,remaining){
 counts[T.length]++;
 if(!examples[T.length])examples[T.length]=T.slice();
 if(T.length===11)return;
 for(let i=0;i<remaining.length;i++){
  const x=remaining[i],U=[...T,x];
  if([1,2,3,4].some(h=>degree(U,x,h)>3))continue;
  if(T.some(y=>degree(U,y,norms[x][y])>3))continue;
  census(U,remaining.slice(i+1));
 }
}
census([0],V.slice(1));
if(counts[9]!==46026||counts[10]!==4320||counts[11]!==0)throw Error("degree census regression");
console.log(JSON.stringify({through_zero:counts,largest_example:examples[10]},null,2));
