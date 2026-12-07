export function encodeSearchFrontier(states){
 const strings=[],pairs=[],axes=[],strMap=new Map(),pairMap=new Map(),axisMap=new Map();
 const id=(list,map,key,value)=>{if(map.has(key))return map.get(key);const i=list.length;list.push(value);map.set(key,i);return i;};
 const rows=states.map(s=>{
   if(!s.initial)return{depth:s.depth,axes:null};
   return{depth:s.depth,axes:s.initial.map(g=>{
     const key=g.map(p=>{const nums=p.map(h=>id(strings,strMap,h,h));return id(pairs,pairMap,nums.join(","),nums);});
     return id(axes,axisMap,key.join(","),key);
   })};
 });
 return{format:"axis-domain-dictionary-v1",strings,pairs,axes,rows};
}

export function decodeSearchFrontier(encoded){
 if(encoded.format!=="axis-domain-dictionary-v1")throw Error("Unknown frontier format");
 return encoded.rows.map(r=>({initial:r.axes?.map(a=>encoded.axes[a].map(p=>encoded.pairs[p].map(i=>encoded.strings[i])))??null,depth:r.depth}));
}
