/** A left-right reflection makes the least label on the left boundary no greater than the least on the right. Enforce the resulting exact right-boundary sum of heights at every event, retaining both orientations and all optional labels. */
export function searchBands(width,height,labels,recover,cap=500000,start=0,end=Infinity) {
 const n=labels.length, usable=new Set();
 const mask=(1n<<BigInt(height+1))-1n;
 for(let i=0;i<n;i++){let attainable=1n;for(let j=0;j<n;j++)if(i!==j){const k=labels[j];attainable=(attainable|(attainable<<BigInt(k))|(attainable<<BigInt(k+1)))&mask;}
  for(let o=0;o<2;o++){const h=labels[i]+o;if(height>=h&&(attainable>>BigInt(height-h)&1n))usable.add(2*i+o);}}
 const suffix=Array(n+1);suffix[n]=new Float64Array(height+1);suffix[n][0]=1;
 for(let i=n-1;i>=0;i--){const k=labels[i],prev=suffix[i+1],cur=Float64Array.from(prev);for(let o=0;o<2;o++)if(usable.has(2*i+o))for(let s=k+o;s<=height;s++)cur[s]+=prev[s-k-o];suffix[i]=cur;}
 const groups=new Map();function retrieve(h){
 if(groups.has(h))return groups.get(h);const stride=6,fields=new Uint32Array(stride*suffix[0][h]);let at=0;
 function emit(start,remain,lo,hi,ol,oh,max,area){
  if(!remain){fields[at++]=lo;fields[at++]=hi;fields[at++]=ol;fields[at++]=oh;fields[at++]=max;fields[at++]=area;return;}
  for(let i=start;i<n&&labels[i]<=remain;i++)for(let o=0;o<2;o++){const k=labels[i],v=k+o,w=2*k+1-v;
   if(!usable.has(2*i+o)||v>remain||!suffix[i+1][remain-v])continue;
   const bl=i<30?1<<i:0,bh=i>=30?1<<(i-30):0;
   emit(i+1,remain-v,lo|bl,hi|bh,ol|(o?bl:0),oh|(o?bh:0),Math.max(max,w),area+k*(k+1));}}
 emit(0,h,0,0,0,0,0,0);if(at!==fields.length)throw Error('Row enumeration mismatch');groups.set(h,fields);return fields;
 }
 function unpack(v,z){const parts=[];for(let word=0;word<2;word++)for(let bits=v[z+word];bits;bits&=bits-1){const bit=bits&-bits,i=(word?30:0)+31-Math.clz32(bit),k=labels[i],h=k+Number(!!(v[z+2+word]&bit));parts.push([k,h,2*k+1-h,i]);}return {lo:v[z],hi:v[z+1],parts,max:v[z+4],area:v[z+5]};}
 let area=0;for(let i=0;i<n;i++)if(usable.has(2*i)||usable.has(2*i+1))area+=labels[i]*(labels[i]+1);
 const exclusions={area:0,frame:0,future:0,opposite:0};const bands=new Map(),partial=[],trace=[],released=new Int16Array(width+1);
 let nodes=0,geometric=0,profiles=0,firstCount=0,ceiling=0,foundAt=0,limited=false,cache=new Set();const totalStarts=suffix[0][height];
 if(area<height*width)return {height,status:'area-excluded',totalStarts,eligibleArea:area,nodes,profiles,bands:[]};
 function allowed(gap,lo,hi,space){if(suffix[0][gap]>3000){let ways=1n;const end=1n<<BigInt(gap),cap=end*2n-1n;for(let i=0;i<n;i++){if(i<30?(lo&(1<<i)):(hi&(1<<(i-30))))continue;const k=labels[i];if(k>gap)break;const a=usable.has(2*i)&&k+1<=space?ways<<BigInt(k):0n,b=usable.has(2*i+1)&&k<=space?ways<<BigInt(k+1):0n;ways=(ways|a|b)&cap;if(ways&end)return true;}return false;}const v=retrieve(gap);for(let z=0;z<v.length;z+=6)if(!(v[z]&lo)&&!(v[z+1]&hi)&&v[z+4]<=space)return true;return false;}

 const rightCache=new Map();function opposite(gap,lo,hi,space,min){
 if(!gap)return true;space=Math.min(space,labels.at(-1)+1);
 const key=gap+'/'+lo+'/'+hi+'/'+space+'/'+min;if(rightCache.has(key))return rightCache.get(key);
 let ways=1n;const end=1n<<BigInt(gap),cap=2n*end-1n;
 for(let i=0;i<n;i++){const k=labels[i];if(k<min)continue;if(k>gap)break;
 if(i<30?(lo&(1<<i)):(hi&(1<<(i-30))))continue;
 const a=usable.has(2*i)&&k+1<=space?ways<<BigInt(k):0n;
 const b=usable.has(2*i+1)&&k<=space?ways<<BigInt(k+1):0n;
 ways=(ways|a|b)&cap;if(ways&end)break;}
 const ok=!!(ways&end);if(rightCache.size<80000)rightCache.set(key,ok);return ok;
 }
 function visit(x,lo,hi,consumed,leftMin){
 if(++nodes>ceiling){limited=true;return false;}
 let t=x+1;while(t<width&&!released[t])t++;
 if(t===width){if(consumed!==width*height||released[width]!==height)return false;
 if(trace.filter(a=>a[1]+a[3]===width).some(p=>p[0]<leftMin))return false;
 profiles++;const [v,count]=recover(height,width,trace);geometric+=count;
 if(v){let m=0n;const xy=v.map(([k,y,x,h,w])=>{m|=1n<<BigInt(k-1);return [k,x,y,w,h]});const key=m.toString(16);if(!bands.has(key))bands.set(key,{mask:key,tiles:xy});}return true;}
 if(!allowed(released[t],lo,hi,width-t)){exclusions.frame++;return false;}
 if(!opposite(height-released[width],lo,hi,width-t,leftMin)){exclusions.opposite++;return false;}
 let sum=0,expr='';for(let j=t;j<=width;j++)if(released[j]){
 if(j<width){sum+=released[j];if(!allowed(sum,lo,hi,width-t)){exclusions.future++;return false;}}expr+=String.fromCharCode(j,released[j]);}
 const key=lo+'/'+hi+'/'+leftMin+'/'+expr;if(cache.has(key))return false;const before=profiles;
 const ranges=retrieve(released[t]);for(let pos=0;pos<ranges.length;pos+=6){if((ranges[pos]&lo)||(ranges[pos+1]&hi)||ranges[pos+4]>width-t)continue;const p=unpack(ranges,pos);
 if(p.parts.some(([k,h,w])=>t+w===width&&k<leftMin))continue;
 for(const [k,h,w]of p.parts){released[t+w]+=h;trace.push([k,t,h,w]);}
 visit(t,lo|p.lo,hi|p.hi,consumed+p.area,leftMin);
 for(const [k,h,w]of p.parts){released[t+w]-=h;trace.pop();}
 if(limited||bands.size>=32)break;}
 if(!limited&&before===profiles&&cache.size<160000)cache.add(key);return false;
 }
 for(let z=start;z<Math.min(end,totalStarts);++z){const p=unpack(retrieve(height),6*z);if(p.max>width)continue;firstCount++;ceiling=nodes+cap;limited=false;
 for(const [k,h,w]of p.parts){released[w]+=h;trace.push([k,0,h,w]);}
 visit(0,p.lo,p.hi,p.area,p.parts[0][0]);if(limited)partial.push(z);
 for(const [k,h,w]of p.parts){released[w]-=h;trace.pop();}
 if(bands.size>=32){foundAt=z;break;}}
 return {height,status:bands.size?'bands':partial.length||start>0||end<totalStarts?'partial':'excluded',eligibleArea:area,totalStarts,firstCount,nodes,profiles,geometric,partial,exclusions,foundAt,bands:[...bands.values()]};
}
