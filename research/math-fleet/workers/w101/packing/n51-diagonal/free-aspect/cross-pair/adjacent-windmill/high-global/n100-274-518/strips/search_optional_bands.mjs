/** Enumerate optional raw oblong inventories on a full-width band. Trace coordinates are in transpose order until the exact perpendicular-axis recovery succeeds. */
export function searchBands(width,height,labels,recover,cap=500000,start=0,end=Infinity) {
 const n=labels.length,empty=()=>({lo:0,hi:0,parts:[],max:0,area:0});
 const rows=Array.from({length:height+1},()=>[]);rows[0].push(empty());
 for(let i=0;i<n;i++){const k=labels[i],bl=i<30?1<<i:0,bh=i>=30?1<<(i-30):0;
 for(let h=height;h>=k;--h)for(let vertical=k;vertical<=k+1&&vertical<=h;vertical++){const w=2*k+1-vertical;
 for(const before of rows[h-vertical])rows[h].push({lo:before.lo|bl,hi:before.hi|bh,parts:[...before.parts,[k,vertical,w,i]],max:Math.max(before.max,w),area:before.area+k*(k+1)});}}
 const usable=new Set();for(const p of rows[height])for(const part of p.parts)usable.add(part[3]*2+part[1]-part[0]);
 const valid=rows.map(rs=>rs.filter(p=>p.parts.every(([k,h,w,i])=>usable.has(i*2+h-k))));
 let area=0;for(let i=0;i<n;i++)if(usable.has(2*i)||usable.has(2*i+1))area+=labels[i]*(labels[i]+1);
 const exclusions={area:0,frame:0,future:0};const bands=new Map(),partial=[],trace=[],released=new Int16Array(width+1);
 let nodes=0,geometric=0,profiles=0,firstCount=0,ceiling=0,foundAt=0,limited=false,cache=new Set();const totalStarts=valid[height].length;
 if(area<height*width)return {height,status:'area-excluded',totalStarts,eligibleArea:area,nodes,profiles,bands:[]};
 function allowed(gap,lo,hi,space){return valid[gap].some(p=>!(p.lo&lo)&&!(p.hi&hi)&&p.max<=space);}
 function visit(x,lo,hi,consumed,leftMin){
 if(++nodes>ceiling){limited=true;return false;}
 let t=x+1;while(t<width&&!released[t])t++;
 if(t===width){if(consumed!==width*height||released[width]!==height)return false;
 if(trace.filter(a=>a[1]+a[3]===width).some(p=>p[0]<leftMin))return false;
 profiles++;const [v,count]=recover(height,width,trace);geometric+=count;
 if(v){let m=0n;const xy=v.map(([k,y,x,h,w])=>{m|=1n<<BigInt(k-1);return [k,x,y,w,h]});const key=m.toString(16);if(!bands.has(key))bands.set(key,{mask:key,tiles:xy});}return true;}
 if(!allowed(released[t],lo,hi,width-t)){exclusions.frame++;return false;}
 let sum=0,expr='';for(let j=t;j<=width;j++)if(released[j]){
 if(j<width){sum+=released[j];if(!allowed(sum,lo,hi,width-t)){exclusions.future++;return false;}}expr+=String.fromCharCode(j,released[j]);}
 const key=lo+'/'+hi+'/'+leftMin+'/'+expr;if(cache.has(key))return false;const before=profiles;
 for(const p of valid[released[t]]){if((p.lo&lo)||(p.hi&hi)||p.max>width-t)continue;
 if(p.parts.some(([k,h,w])=>t+w===width&&k<leftMin))continue;
 for(const [k,h,w]of p.parts){released[t+w]+=h;trace.push([k,t,h,w]);}
 visit(t,lo|p.lo,hi|p.hi,consumed+p.area,leftMin);
 for(const [k,h,w]of p.parts){released[t+w]-=h;trace.pop();}
 if(limited||bands.size>=32)break;}
 if(!limited&&before===profiles&&cache.size<160000)cache.add(key);return false;
 }
 for(let z=start;z<Math.min(end,totalStarts);++z){const p=valid[height][z];if(p.max>width)continue;firstCount++;ceiling=nodes+cap;limited=false;
 for(const [k,h,w]of p.parts){released[w]+=h;trace.push([k,0,h,w]);}
 visit(0,p.lo,p.hi,p.area,p.parts[0][0]);if(limited)partial.push(z);
 for(const [k,h,w]of p.parts){released[w]-=h;trace.pop();}
 if(bands.size>=32){foundAt=z;break;}}
 return {height,status:bands.size?'bands':partial.length||start>0||end<totalStarts?'partial':'excluded',eligibleArea:area,totalStarts,firstCount,nodes,profiles,geometric,partial,exclusions,foundAt,bands:[...bands.values()]};
}
