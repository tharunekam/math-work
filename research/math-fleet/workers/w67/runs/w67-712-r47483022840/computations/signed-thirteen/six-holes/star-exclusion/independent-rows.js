function independentlyRebuildRowCertificate(entry,packet,box){
 const {lo,hi,pairs,pos,ph,holes,degrees,cap,size}=box,n=13,all=8191;
 if(box.excluded)throw Error("cannot build rows for an empty pair box");
 const idBy=new Int32Array(n*8192);idBy.fill(-1);
 const centers=[],outMasks=[];
 const hd=Array.from({length:n},(_,u)=>holes.filter(h=>h>>u&1).length);
 for(let u=0;u<n;u++)for(let mask=0;mask<=all;mask++){
   if((mask>>u&1)||size[mask]>7)continue;
   const count=size[mask];if(count*(count-1)/2>66-degrees[u]-2*hd[u])continue;
   if(holes.some(h=>(h>>u&1)&&size[h&mask]>=2))continue;
   let valid=true;
   for(let j=0;j<pairs.length;j++){
     const [a,b]=pairs[j],f=11-lo[j]-2*ph[j];
     if(a===u&&(mask>>b&1)&&f<count-1)valid=false;
     else if(b===u&&(mask>>a&1)&&f<count-1)valid=false;
     else if((mask>>a&1)&&(mask>>b&1)&&f<1)valid=false;
     if(!valid)break;
   }
   if(!valid)continue;
   idBy[u*8192+mask]=centers.length;centers.push(u);outMasks.push(mask);
 }
 const permutations=[];
 function permute(prefix,remaining){
   if(!remaining.length){permutations.push(prefix);return;}
   for(let i=0;i<remaining.length;i++)permute(prefix.concat(remaining[i]),remaining.filter((_,j)=>j!==i));
 }
 permute([],Array.from({length:holes.length},(_,i)=>i));
 const key=v=>degrees[v]+"/"+entry.signatures[v],buckets=new Map();
 for(let v=0;v<n;v++){const k=key(v);if(!buckets.has(k))buckets.set(k,[]);buckets.get(k).push(v);}
 const maps=[];
 for(const perm of permutations){
   const used=new Map(),map=[];let available=true;
   for(let v=0;v<n;v++){
     let nextMask=0;for(let k=0;k<holes.length;k++)if(entry.signatures[v]>>k&1)nextMask|=1<<perm[k];
     const color=degrees[v]+"/"+nextMask,pos=used.get(color)||0;
     const bucket=buckets.get(color);
     if(!bucket||pos>=bucket.length){available=false;break;}
     map.push(bucket[pos]);used.set(color,pos+1);
   }
   if(available&&map.some((x,i)=>x!==i))maps.push(map);
 }
 for(const bucket of buckets.values())for(let k=1;k<bucket.length;k++){
   const map=Array.from({length:n},(_,i)=>i),a=bucket[k-1],b=bucket[k];map[a]=b;map[b]=a;maps.push(map);
 }
 const parent=Int32Array.from({length:centers.length},(_,i)=>i);
 function find(x){while(parent[x]!==x){parent[x]=parent[parent[x]];x=parent[x];}return x;}
 for(const map of maps){
   const images=new Uint16Array(8192);
   for(let m=1;m<=all;m++)images[m]=images[m&(m-1)]|(1<<map[31-Math.clz32(m&-m)]);
   for(let id=0;id<centers.length;id++){
     const next=idBy[map[centers[id]]*8192+images[outMasks[id]]];if(next<0)throw Error("group generator changes domain");
     const a=find(id),b=find(next);if(a!==b)parent[b]=a;
   }
 }
 const columns=new Map(),orbit=new Int32Array(centers.length);
 for(let id=0;id<centers.length;id++){const rep=find(id);if(!columns.has(rep))columns.set(rep,columns.size);orbit[id]=columns.get(rep);}
 const quads=[];for(let m=0;m<=all;m++)if(size[m]===4&&!holes.some(h=>(h&m)===h))quads.push(m);
 const choose2=d=>d*(d-1)/2;
 const choose3=d=>d*(d-1)*(d-2)/6;
 for(const selected of packet.selected){
   const words=selected.label.split(" "),coefficients=new Int32Array(packet.variables);
   let rhs,coefficient;
   if(words[0]==="row"){
     const v=Number(words[1]),sign=words[2]==="upper"?1:-1;rhs=sign;coefficient=u=>u===v?sign:0;
   }else if(words[0]==="vertex"&&words[1]==="forks"){
     const v=Number(words[2]),sign=words[3]==="upper"?1:-1;
     rhs=sign*(66-degrees[v]-2*hd[v]);
     coefficient=(u,m)=>sign*(u===v?choose2(size[m]):(m>>v&1)*(size[m]-1));
   }else if(words[0]==="pair"){
     const a=Number(words[2]),b=Number(words[3]),p=pos[a][b];const sign=words[1]==="lower"?-1:1;rhs=sign*(11-(sign<0?hi[p]:lo[p])-2*ph[p]);
     coefficient=(u,m)=>sign*((u===a?(m>>b&1)*(size[m]-1):u===b?(m>>a&1)*(size[m]-1):((m>>a&1)&(m>>b&1))));
   }else if(words[0]==="no"&&words[1]==="opposite"){
     const a=Number(words[2]),b=Number(words[3]);rhs=1;coefficient=(u,m)=>u===a?(m>>b&1):u===b?(m>>a&1):0;
   }else if(words[0]==="triple"&&words[1]==="capacity"){
     const t=Number(words[2]);rhs=1-Number(holes.includes(t));coefficient=(u,m)=>(t>>u&1)&&(m&(t^(1<<u)))===(t^(1<<u))?1:0;
   }else if(words[0]==="hole-free"&&words[1]==="arc"){
     const t=Number(words[3]),k=size[t];if(holes.some(h=>(h&t)===h))throw Error("forest bound on retained hole");
     rhs=k-choose2(k);coefficient=(u,m)=>(t>>u&1)?-size[m&t]:0;
   }else if(words[0]==="induced"&&words[1]==="cap"){
     const subset=Number(words[2]),k=size[subset],h=holes.filter(hole=>(hole&subset)===hole).length;
     rhs=cap(k,h)+h-choose3(k);
     coefficient=(u,m)=>(subset>>u&1)?-choose2(size[m&subset]):0;
   }else if(words[0]==="source"&&words[1]==="count"){
     const subset=Number(words[2]);let maxLow=0;
     for(let m=subset;;m=(m-1)&subset){
       if(size[m]>maxLow&&!quads.some(q=>(q&m)===q))maxLow=size[m];
       if(m===0)break;
     }
     rhs=maxLow-size[subset];
     coefficient=(u,m)=>(subset>>u&1)&&size[m&subset]>=2?-1:0;
   }else throw Error("unknown selected row "+selected.label);
   if(rhs!==selected.rhs)throw Error("RHS mismatch "+selected.label);
   for(let i=0;i<centers.length;i++)coefficients[orbit[i]]+=coefficient(centers[i],outMasks[i]);
   const other=new Map(selected.terms);
   for(let j=0;j<coefficients.length;j++)if(coefficients[j]!== (other.get(j)||0))throw Error("coefficient mismatch "+selected.label+" "+j);
 }
 return {case:entry.index,selected_rows:packet.selected.length,labelled_rows:centers.length,automorphism_generators:maps.length,row_orbits:columns.size,LP_variables:packet.variables,all_coefficients_and_bounds_match:true};
}
module.exports=independentlyRebuildRowCertificate;
