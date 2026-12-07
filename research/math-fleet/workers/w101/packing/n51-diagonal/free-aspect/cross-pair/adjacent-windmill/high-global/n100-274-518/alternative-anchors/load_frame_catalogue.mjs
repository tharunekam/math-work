/** Reconstruct the 83,210 distinct physical rectangle keys used for N100.
 * read(path) supplies parsed JSON at the pinned worker revision. The original
 * manifests carry the immutable construction references used by each row.
 */
export async function loadFrameCatalogue(root,read,combinedPool) {
 const area=root+'free-aspect/cross-pair/adjacent-windmill/high-global/n100-274-518/';
 const local=area+'alternative-anchors/',other=root+'free-aspect/jandhyala-lifts/free-rectangle/alt748/';
 async function series(list,callback){
   const result=[];
   for(let i=0;i<list.length;i+=4){
     const batch=await Promise.all(list.slice(i,i+4).map(callback));result.push(...batch);
   }
   return result;
 }
 const [rect,square,jand,singular,original,three]=await Promise.all([
   read(local+'rectangle-manifest.json'),read(local+'square-manifest.json'),read(local+'jandhyala-panel-delta.json'),
   read(local+'singular-jandhyala-panel-delta.json'),read(area+'minimum-macro-partitions.json'),read(other+'three-panel-index.json')]);
 const r=(await series(rect.files,async ([f])=>(await read(local+f)).rows)).flat();
 const squares=(await series(square.files,async ([f])=>await read(local+f))).flat();
 const base=combinedPool(r,squares,[...jand.rows,...singular.rows],original.rectangles);
 const keys=new Set(base.map(([,r])=>r.slice(0,3).join('/'))),add=[];
 const indexes=await series(Array.from({length:19},(_,i)=>i*12),n=>read(other+'index-'+String(n).padStart(3,'0')+'.json'));
 for(const packet of await series(indexes.flat().flatMap(p=>p.chunks),async ([f,ref])=>{
   const d=await read(other+f);
   return d.rows.map((z,i)=>{const [a,b,m]=z.key.split('/');return [Number(a),Number(b),m,['alt748',f,ref,i]];});
 }))for(const row of packet){const k=row.slice(0,3).join('/');if(!keys.has(k)){keys.add(k);add.push(row);}}
 for(const packet of await series(three.files,async ([f,ref])=>{
   const d=await read(other+f);return d.rows.map(([m,s],i)=>[s,s,m,['three-panel',f,ref,i]]);
 }))for(const row of packet){const k=row.slice(0,3).join('/');if(!keys.has(k)){keys.add(k);add.push(row);}}
 if(r.length!==64544||squares.length!==6968||base.length!==71847||add.length!==11363)throw Error('physical rectangle inventory changed');
 return [...base,...add.map(row=>[BigInt('0x'+row[2]),row])];
}
