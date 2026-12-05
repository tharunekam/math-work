function quotientCertificate(packet) {
  const rows=packet.database;
  function vertexMasks(n,edges) {
    const adj=Array(n).fill(0);
    for (const [a,b] of edges) {adj[a] |= 1<<b; adj[b] |= 1<<a}
    return adj;
  }
  const masks=rows.map(r=>vertexMasks(r[0],r[1]));
  const bits=m=>{const out=[];while(m){const b=m&-m;out.push(31-Math.clz32(b));m^=b}return out};
  const pop=m=>{let c=0;while(m){c++;m&=m-1}return c};
  function signature(adj) {
    let labels=adj.map(pop),prior='',desc;
    for(let t=0;t<adj.length;t++) {
      desc=adj.map((v,i)=>labels[i]+'-'+bits(v).map(j=>labels[j]).sort((a,b)=>a-b).join(','));
      const names=[...new Set(desc)].sort(),rank=new Map(names.map((s,i)=>[s,i]));
      labels=desc.map(c=>rank.get(c));
      const stable=labels.join(',');if(stable===prior)break;prior=stable;
    }
    return adj.length+'/'+adj.map(pop).sort((a,b)=>a-b).join(',')+'/'+desc.slice().sort().join('|');
  }
  function findMap(small,big) {
    if(small.length>big.length)return null;
    const degrees=big.map(pop);
    const domains=small.map(m=>degrees.reduce((acc,d,i)=>d>=pop(m)?acc|(1<<i):acc,0));
    const map=Array(small.length).fill(-1);
    function extend(used) {
      let pivot=-1,size=100,options=0;
      for(let a=0;a<map.length;a++) if(map[a]<0) {
        let allowed=domains[a]&~used;
        for(const b of bits(small[a]))if(map[b]>=0)allowed &= big[map[b]];
        const count=pop(allowed);if(!count)return false;
        if(count<size){size=count;pivot=a;options=allowed}
      }
      if(pivot<0)return true;
      for(const j of bits(options)){map[pivot]=j;if(extend(used|(1<<j)))return true;map[pivot]=-1}
      return false;
    }
    return extend(0)?map:null;
  }
  const classes=new Map(),first=[],embeddings=[];
  for(let i=0;i<rows.length;i++){
    const sig=signature(masks[i]), group=classes.get(sig)||[];
    let found=false;
    for(const j of group){
      const names=findMap(masks[j],masks[i]);if(names){first[i]=j;embeddings[i]=names;found=true;break}
    }
    if(!found){group.push(i);classes.set(sig,group);first[i]=i;embeddings[i]=masks[i].map((_,j)=>j)}
  }
  function packNames(names){if(names.every((x,i)=>x===i))return 0;return names.reduce((n,x,i)=>n+(BigInt(x)<<(5n*BigInt(i))),0n).toString()}
  const used=new Set();
  function reachable(i){if(used.has(i))return;used.add(i);for(const [,act] of rows[i][4])if(act%2===0)reachable(first[act/2])}
  reachable(packet.root_index);
  const order=[...used].sort((a,b)=>a-b),rank=new Map(order.map((v,i)=>[v,i]));
  const out=order.map(i=>{const r=rows[i];return [...r.slice(0,4),r[4].map(([key,act])=>act%2?[key,act,0]:[key,2*rank.get(first[act/2]),packNames(embeddings[act/2])])]});
  return {...packet,root_index:out.length-1,database:out};
}

function rowDeclarations(packet) {
  const pair = p => '('+p[0]+','+p[1]+')';
  const move = m => '('+m[0]+','+m[1]+','+m[2]+')';
  const list = xs => '['+xs.join(',')+']';
  const declarations=packet.database.map(([count,edges,pivot,denials,moves],i) =>
    'private def certRow'+i+' : QuotientRow :=\n  ⟨'+count+', '+
    list(edges.map(pair))+', '+pivot+', '+list(denials)+', '+list(moves.map(move))+'⟩');
  declarations.push('private def certificateRows : Array QuotientRow := #['+
    packet.database.map((_,i)=>'certRow'+i).join(',')+']');
  declarations.push('private def certificateDB (i : Nat) : QuotientRow := certificateRows.getD i default');
  return declarations.join('\n\n')+'\n';
}

const {readFileSync,writeFileSync} = require('node:fs');
const src=JSON.parse(readFileSync(process.argv[2] || 'triangle16.json','utf8'));
const packet=quotientCertificate(src);
writeFileSync(process.argv[3] || 'triangle16-quotient.json', JSON.stringify(packet)+'\n');
writeFileSync(process.argv[4] || 'Rows.lean.inc', rowDeclarations(packet));
