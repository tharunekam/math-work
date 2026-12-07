function enumerateLeaves(rules, target, largest, ceiling=50000){
 const byParent=Array.from({length:largest+1},()=>[]);for(const[p,h]of rules){if(p>largest)continue;const mask=BigInt("0x"+h),children=[];let m=mask;while(m){const bit=m&-m;children.push(bit.toString(2).length);m^=bit;}if(children.some(c=>c>=p))throw Error("nondecreasing substitution");byParent[p].push([h,children]);}
 const goal=BigInt("0x"+target),domains=Array.from({length:largest+1},()=>new Map),stats=[];
 for(let p=1;p<=largest;p++){const possibilities=domains[p],before=1n<<BigInt(p-1);if(before&goal)possibilities.set(before.toString(16),null);
  for(const[h,children]of byParent[p]){if(children.some(k=>!domains[k].size))continue;const ordered=children.slice().sort((a,b)=>domains[a].size-domains[b].size);
   function fill(i,used,path){if(i===ordered.length){const key=used.toString(16);if(!possibilities.has(key))possibilities.set(key,[h,...path]);if(possibilities.size>ceiling)throw Error("terminal inventory ceiling exceeded");return;}
    const k=ordered[i];for(const leaf of domains[k].keys()){const m=BigInt("0x"+leaf);if(!(used&m))fill(i+1,used|m,[...path,[k,leaf]]);}}
   fill(0,0n,[]);
  }
  stats.push(possibilities.size);
 }return {domains,stats};
}
function joinLeafSlots(positions,target,domains){
 const goal=BigInt("0x"+target),labels=[];let q=BigInt("0x"+positions);while(q){const b=q&-q;labels.push(b.toString(2).length);q^=b;}const empty=labels.filter(k=>!domains[k].size);if(empty.length)return {empty,nodes:0,answer:null};labels.sort((a,b)=>domains[a].size-domains[b].size);let nodes=0,answer=null;
 function join(i,used,path){nodes++;if(i===labels.length){if(used===goal)answer=path;return;}const k=labels[i];for(const leaf of domains[k].keys()){const bit=BigInt("0x"+leaf);if(!(used&bit))join(i+1,used|bit,[...path,[k,leaf]]);if(answer)return;}}
 join(0,0n,[]);return{empty,nodes,answer};
}
export {enumerateLeaves,joinLeafSlots};
