export function recoverCoordinates(width,heightLimit,schedule) {
 const height=new Int16Array(width),groups=Array.from({length:heightLimit},()=>[]);
 schedule.forEach((rectangle,i)=>groups[rectangle[1]].push(i));
 const used=new Array(schedule.length).fill(false),out=[],dead=new Set();let nodes=0;
 function search(left,mask) {
  nodes++;
  if(!left)return height.every(v=>v===heightLimit);
  let x=0;
  for(let j=1;j<width;j++)if(height[j]<height[x])x=j;
  const y=height[x];if(y===heightLimit)return false;
  let end=x+1;while(end<width&&height[end]===y)end++;
  const key=mask.toString(36)+":"+String.fromCharCode(...height);if(dead.has(key))return false;
  for(const i of groups[y]){
   if(used[i])continue;
   const [k,start,w,h]=schedule[i];
   if(w>end-x)continue;
   used[i]=true;for(let j=x;j<x+w;j++)height[j]+=h;out.push([k,x,y,w,h]);
   if(search(left-1,mask|1n<<BigInt(i)))return true;
   out.pop();for(let j=x;j<x+w;j++)height[j]-=h;used[i]=false;
  }
  dead.add(key);return false;
 }
 const found=search(schedule.length,0n);
 return [found?out:null,nodes];
}

