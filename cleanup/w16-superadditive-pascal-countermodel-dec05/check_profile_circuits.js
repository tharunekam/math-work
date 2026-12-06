function replay(){
 const b=[1,2,3,4,7,8,9,12,18,20,21,24,26], m=5,n=b.length,pop=x=>{let c=0;for(;x;x&=x-1)c++;return c;};
 const assert=(v,msg)=>{if(!v)throw new Error(msg);};
 const R=[0,1,3,6,9,14],degrees=Array.from({length:m},(_,i)=>b.filter(x=>x&(1<<i)).length);
 assert(degrees.every(d=>d>=4&&d<=5),"anchor degrees");
 let pure=0,mixed=0,intersect=0,def=0,minimal=0,unique=0;
 for(let p=1;p<32;p++){const c=b.filter(x=>(x&p)===0).length;assert(c<=R[6-pop(p)]-1-(5-pop(p)),`pure ${p}`);pure++;}
 for(let i=0;i<m;i++)for(let p=0;p<32;p++)if(!(p&(1<<i))){const c=b.filter(x=>(x&(1<<i))&&!(x&p)).length;assert(c<=5-pop(p),`mixed ${i} ${p}`);mixed++;}
 const edges=new Map(),contains=new Uint8Array(1<<n);
 for(let t=1;t<(1<<n);t++){
   let union=0,disj=[],verts=[],prior=false;
   for(let i=0;i<n;i++)if(t&(1<<i)){union|=b[i];verts.push(i);prior ||= !!contains[t^(1<<i)];}
   for(let i=0;i<verts.length;i++)for(let j=i+1;j<verts.length;j++)if(!(b[verts[i]]&b[verts[j]]))disj.push([verts[i],verts[j]]);
   const d=verts.length>pop(union);contains[t]=+(prior||d);
   if(!disj.length){intersect++;assert(!d,`intersect family ${t}`);}
   if(d){def++;if(!prior)minimal++;if(disj.length===1){unique++;const key=disj[0].join(",");if(!edges.has(key))edges.set(key,{edge:disj[0],vertices:verts,union,pins:pop(union)});}}
 }
 const triangles=[];
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let k=j+1;k<n;k++)if(edges.has(`${i},${j}`)&&edges.has(`${i},${k}`)&&edges.has(`${j},${k}`))triangles.push([i,j,k]);
 assert(triangles.some(t=>t.join(",")==="0,5,8"),"forced triangle");
 return {support_masks:b,anchor_blue_degrees:degrees,pure_caps:pure,mixed_caps:mixed,nonempty_subsets:(1<<n)-1,intersecting_families:intersect,deficient_sets:def,minimal_deficient_sets:minimal,unique_disjoint_pair_deficient_sets:unique,forced_edges:[...edges.values()],forced_triangles:triangles};
}
console.log(JSON.stringify(replay(),null,2));
