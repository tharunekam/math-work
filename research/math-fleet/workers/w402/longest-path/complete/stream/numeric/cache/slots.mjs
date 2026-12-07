import {inspectOrder} from '../inspect.mjs';

// Interval coloring for backwards proof references. A source reserves a slot
// at its preorder entry (before it seals). The slot becomes free strictly
// after its last use. Overwriting any already dead slot cannot affect lookup.
export function slots(order, rows){
 const last=new Map(),uses=new Map(),refs=[];
 for(const [i,row]of rows.entries())if(row[0][1]===23n){
   const r=Number(row[1][1]),j=(r%2===0?r/2:i-1-Math.floor(r/2));
   if(!(j>=0&&j<i)||rows[j][0][1]===23n)throw Error('non-pivot reference');
   last.set(j,i);uses.set(j,(uses.get(j)??0)+1);refs[i]=j;
 }
 const idle=[], ends=new Map(),held=new Map(),back=new Map();let peak=0,allocated=0,wide=0;
 const assignments=[], emitted=[],lastHits=[];
 function put(x){let i=idle.length;while(i>0){const p=(i-1)>>1;if(idle[p]<=x)break;idle[i]=idle[p];i=p;}idle[i]=x;}
 function take(){if(!idle.length)return allocated++;const v=idle[0],end=idle.pop();if(idle.length){let i=0;while(2*i+1<idle.length){let j=2*i+1;if(j+1<idle.length&&idle[j+1]<idle[j])j++;if(idle[j]>=end)break;idle[i]=idle[j];i=j;}idle[i]=end;}return v;}
 for(const [i,row]of rows.entries()){
   for(const prior of ends.get(i)??[]){const id=held.get(prior);if(back.get(id)!==prior)throw Error('clobbered slot');held.delete(prior);back.delete(id);put(id);}
   let slot=null;
   if(last.has(i)){
     slot=take();if(back.has(slot))throw Error('occupied slot');held.set(i,slot);back.set(slot,i);
     const end=last.get(i)+1;if(!ends.has(end))ends.set(end,[]);ends.get(end).push(i);
     assignments.push([i,slot,last.get(i)]);peak=Math.max(peak,held.size);wide=Math.max(wide,slot+1);
   }
   if(refs[i]!==undefined){
     const id=held.get(refs[i]);if(id===undefined||back.get(id)!==refs[i])throw Error('missed reference');
     emitted.push({reference:id});
     if(last.get(refs[i])===i)lastHits.push(i);
   }else emitted.push({pivot:Number(row[0][1]),keep:slot});
 }
 if(wide!==peak)throw Error('interval coloring not tight');
 return {assignments,emitted,summary:{order,nodes:rows.length,references:refs.filter(x=>x!==undefined).length,
  sources:assignments.length,peak,depth:Math.ceil(Math.log2(Math.max(1,peak))),singleUse:[...uses.values()].filter(x=>x===1).length,
  cacheWritesSaved:rows.length-assignments.length,lastHits:lastHits.length}};
}

if(process.argv[1]&&import.meta.url.endsWith('/'+process.argv[1].split(/[\\/]/).pop()))console.log(JSON.stringify(Array.from({length:19},(_,i)=>slots(i+3,inspectOrder(i+3).rows).summary),null,2));
