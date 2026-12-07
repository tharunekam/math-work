export function encodeBlocks(rows,aliases,units,source){
 const adv=source.match(/noncomputable def longMask : Nat := 0x([0-9a-f]+)/)[1];const long=i=>{let s=adv.length-1-(i>>>2);return s>=0&&!!(parseInt(adv[s],16)&(1<<(i%4)));};
 const ids=new Map(units.map((pos,k)=>[pos,k])),info=units.map(root=>({root,p:-1,extra:[],keeps:new Set(),act:[]})),owners=new Int32Array(rows.length),at=new Int32Array(rows.length),stack=[],refs=new Map(aliases.map(x=>[x.position,x]));
 for(let i=0;i<rows.length;i++){while(stack.length&&rows[stack.at(-1)].e<=i)stack.pop();if(ids.has(i)){const k=ids.get(i),curr=info[k],prev=stack.at(-1),base=prev===undefined?[0,0]:rows[prev].g,g=rows[i].g;if(prev!==undefined){curr.p=ids.get(prev);info[curr.p].act.push([23,k]);}for(let a=0;a<g.length;a++){if((base[a]||0)&~g[a])throw Error('root edge removed');for(let b=0;b<a;b++)if((g[a]&(1<<b))&&!((base[a]||0)&(1<<b)))curr.extra.push([a,b]);}stack.push(i);}
 let k=ids.get(stack.at(-1)),c=info[k],p=rows[i].p;owners[i]=k;at[i]=c.act.length;if(p===25){let r=refs.get(i),j=r.previous;if(owners[j]===k){c.act.push([24,at[j],r.rank]);c.keeps.add(at[j]);}else{if(!ids.has(j)||ids.get(j)>=k)throw Error('ordered copy');c.act.push([25,ids.get(j),r.rank]);}}else c.act.push([p+(p<22&&long(i)?32:0)]);}
 const instructions=[],table=[],shapes=[],retained=[],index=[];let position=0;function varint(a,n){let v=BigInt(n);while(v>=128n){a.push(Number(v%128n)+128);v>>=7n;}a.push(Number(v));}
 function header(a,b,c){if(a>=131072||b>=16384||c>=131072)throw Error('header size');let bits=BigInt(a)+(BigInt(b)<<17n)+(BigInt(c)<<31n);for(let j=0;j<6;j++){table.push(Number(bits&255n));bits>>=8n;}}
 for(let k=0;k<info.length;k++){const r=info[k],start=instructions.length;header(start,shapes.length,position);shapes.push(rows[r.root].g.length);varint(shapes,r.p<0?0:r.p-k);shapes.push(r.extra.length);for(let e of r.extra)shapes.push(...e);
   for(let j=0;j<r.act.length;j++){let [tag,dest,rank]=r.act[j];if(r.keeps.has(j)){let pos=position+j;retained[pos>>>3]=(retained[pos>>>3]||0)|(1<<(pos%8));}instructions.push(tag);if(tag===23||tag===24||tag===25){varint(instructions,(tag===24?j:k)-dest);if(tag!==23)varint(instructions,rank);}}
   index.push({id:k,root:r.root,begin:start,length:instructions.length-start,position,nodes:r.act.length});position+=r.act.length;}
 header(instructions.length,shapes.length,position);const keep=Array.from({length:Math.ceil(position/8)},(_,i)=>retained[i]||0);
 return {bytes:{instructions,units:table,roots:shapes,retained:keep},index};
}
