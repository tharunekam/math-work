export function replayProjectionCertificate(input,exceptions,options={}){
 const {width,height,labels}=input,n=labels.length;
 if(n>30+1)throw Error("independent implementation uses at most 31 labels");
 const full=2**n-1,bits=labels.map((_,i)=>2**i),widths=labels.flatMap(k=>[k,k+1]),heights=labels.flatMap(k=>[k+1,k]);
 const rootReports=Array.from({length:exceptions.length},()=>({boundaries:0,visits:0,finishable:0})),recorded=exceptions.map(a=>new Set(a)),foundRoots=Array.from({length:exceptions.length},()=>[]);
 let ordinal=0,certificateValid=true;
 function eachGroup(mask,widthLeft,demand,visitor){
  const eligible=[];for(let i=0;i<n;i++)if(mask&bits[i]&&input.lower[i]<=width-widthLeft&&width-widthLeft<=input.upper[i]&&labels[i]<=demand&&labels[i]<=widthLeft)eligible.push(i);
  const size=eligible.length;
  const attainable=Array(size+1).fill(0n);
  attainable[0]=1n;
  for(let j=0;j<size;j++){
   const i=eligible[j],prev=attainable[j];let z=prev;
   if(widths[2*i]<=widthLeft)z|=prev<<BigInt(heights[2*i]);
   if(widths[2*i+1]<=widthLeft)z|=prev<<BigInt(heights[2*i+1]);attainable[j+1]=z;
  }
  if(!((attainable[size]>>BigInt(demand))&1n))return false;
  const partial=[];function visit(j,h){
   if(!h)return visitor(partial);
   if(!j||!((attainable[j]>>BigInt(h))&1n))return false;
   const i=eligible[j-1];
   for(const c of[2*i+1,2*i]){if(widths[c]>widthLeft||heights[c]>h)continue;partial.push(c);const finished=visit(j-1,h-heights[c]);partial.pop();if(finished)return true;}
   return visit(j-1,h);
  }return visit(size,demand);
 }
 function check(rank,group,right){
  const permitByEnd=Array(2*n).fill(0n),forbidByUse=Array(n).fill(0n),initialRight=right===null?-1n:(1n<<BigInt(right.length))-1n;
  if(right)for(let j=0;j<right.length;j++)for(const c of right[j].group){const b=1n<<BigInt(j);permitByEnd[c]|=b;forbidByUse[c>>1]|=b;}
  let total=0;
  function descend(events,available,at,perm){
   if(!perm)return false;
   let x=at;
   while(x<width&&events[x]===0)x++;
   if(x===width)return !available&&events[x]===height;
   for(let j=0;j<n;j++)if((available&bits[j])&&input.upper[j]<x)return false;
   total++;
   const deficit=events[x];
   return eachGroup(available,width-x,deficit,g=>put(events,available,x,perm,g));
  }
  function put(events,available,x,perm,parts){
   const e=events.slice();e[x]=0;
   for(const c of parts){const j=c>>1,end=x+widths[c];
    if ((x===0||end===width)&&labels[j]<input.margin || (x>0&&x<input.margin) || (end<width&&end>width-input.margin)) return false;
    if(x<input.lower[j]||x>input.upper[j])return false;
    e[end]+=heights[c];available-=bits[j];
    if(right!==null)perm&=end===width?permitByEnd[c]:~forbidByUse[j];}
   return descend(e,available,x+1,perm);
  }
  const events=new Int16Array(width+1),value=put(events,full,0,initialRight,group);
  rootReports[rank].boundaries++;rootReports[rank].visits+=total;if(value)rootReports[rank].finishable++;
  return value;
 }
 // Root ordinals follow omit, first orientation, second orientation in ascending label order.
 const suffix=Array(n+1).fill(1n),rootGroup=[];for(let i=n-1;i>=0;i--){const v=suffix[i+1];let z=v;for(const c of[2*i,2*i+1])if(widths[c]<=width)z|=v<<BigInt(heights[c]);suffix[i]=z;}
 function root(i,h){
  if(!h){const id=ordinal++;if(recorded[0].has(id)){foundRoots[0].push({id,group:rootGroup.slice()});return}if(check(0,rootGroup,null))throw Error("Excluded initial projection exists");return;}
  if(i>=n||!((suffix[i]>>BigInt(h))&1n))return;root(i+1,h);
  for(const c of[2*i,2*i+1])if(input.lower[i]===0&&labels[i]>=input.margin&&widths[c]<=width&&heights[c]<=h){rootGroup.push(c);root(i+1,h-heights[c]);rootGroup.pop();}
 }
 root(0,height);
 for(let rank=1;rank<exceptions.length;rank++){
  const previous=foundRoots[rank-1];
  // All surviving starts are admissible end patterns by reflection.
  for(const p of previous){if(recorded[rank].has(p.id))foundRoots[rank].push(p);else if(check(rank,p.group,null))throw Error("Right-boundary exclusion failed");}
 }
 for(let j=0;j<exceptions.length;j++)if(foundRoots[j].length!==exceptions[j].length)throw Error("Certificate references nonexistent boundaries");
 const final=foundRoots.at(-1);if(final.length)throw Error('Unresolved roots in asymmetric origin domains');for(const a of final)for(const b of final){let possible=true;for(const c of a.group)if(widths[c]<width&&b.group.some(t=>(t>>1)===(c>>1)))possible=false;if(possible)throw Error("Unresolved boundary pair");}
 return{ordinal,rootReports,residual:final,independent:true};
}
