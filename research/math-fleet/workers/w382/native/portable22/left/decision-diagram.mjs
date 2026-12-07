/** Intern equal suffix languages at each physical variable; zero-suppress only a forced absence. */
export function encode(words,order,zeroSuppressed=true) {
  if(order.length!==45||new Set(order).size!==45||order.some(i=>i<0||i>=45))throw Error('physical permutation');
  const q=Array.from({length:45},(_,i)=>2**i);
  const source=words.map(w=>{
    let v=0;
    for(let j=0;j<45;j++)if((Math.floor(w/q[order[j]])%2)===1)v+=q[j];
    return v;
  }).sort((a,b)=>a-b);
  let locations=source,children=source.map(()=>1),id=2;
  const layers=[];
  for(let level=0;level<45;level++){
    const table=new Map(),edges=[],next=[],nextChild=[];
    for(let k=0;k<locations.length;){
      const parent=Math.floor(locations[k]/2);
      let no=0,yes=0;
      if(locations[k]%2===0){no=children[k++];}
      if(k<locations.length&&locations[k]===2*parent+1){yes=children[k++];}
      let out;
      if(zeroSuppressed?yes===0:yes===no)out=no;
      else{
        const pair=no+','+yes;
        out=table.get(pair);
        if(out===undefined){out=id++;table.set(pair,out);edges.push([no,yes]);}
      }
      next.push(parent);nextChild.push(out);
    }
    layers.push(edges);locations=next;children=nextChild;
  }
  if(children.length!==1||locations[0]!==0)throw Error('root mismatch');
  return {order,zero_suppressed:zeroSuppressed,layers,root:children[0]};
}
export function decode(dag){
  const pairs=[[0,0],[0,0]],levels=[-1,-1],counts=[0,1],enumeration=[];
  for(const [level,entries] of dag.layers.entries())for(const p of entries){
    const id=levels.length;
    if(!p.every(child=>Number.isInteger(child)&&child>=0&&child<id&&levels[child]<level))throw Error('edge order');
    pairs.push(p);levels.push(level);
    if(dag.zero_suppressed)counts.push(counts[p[0]]+counts[p[1]]);
    else counts.push(p.reduce((s,c)=>s+counts[c]*2**(level-levels[c]-1),0));
  }
  function walk(id,top,w){
    if(id===0)return;
    if(!dag.zero_suppressed&&levels[id]<top){walk(id,top-1,w);walk(id,top-1,w+2**dag.order[top]);return;}
    if(id===1){enumeration.push(w);return;}
    const level=levels[id], [no,yes]=pairs[id];
    walk(no,level-1,w);
    walk(yes,level-1,w+2**dag.order[level]);
  }
  walk(dag.root,44,0);
  const rootCount=counts[dag.root]*(dag.zero_suppressed?1:2**(44-levels[dag.root]));
  if(rootCount!==enumeration.length)throw Error('path multiplicity mismatch');
  enumeration.sort((a,b)=>a-b);
  return enumeration;
}
