/** Compare a guarded binary decision diagram walk with projected physical incidences. */
export function guardedIncidences(table,lefts) {
  const {root,encoded}=table,positive=[];
  function children(id,j){
    if(id<2)return [id,id];
    const row=encoded[id-2],level=row%32;
    if(level>j)throw Error('unordered diagram');
    if(level<j)return [id,id];
    const pair=Math.floor(row/32);return [Math.floor(pair/32768),pair%32768];
  }
  function collect(id,j,mask){
    if(!id)return;
    if(j<0){if(id!==1)throw Error('unfinished diagram');positive.push(mask);return;}
    const [no,yes]=children(id,j);
    collect(no,j-1,mask);collect(yes,j-1,mask+2**j);
  }
  collect(root,21,0);
  if(positive.length!==41942)throw Error('bad positive count');
  const lines=[],cache=new Map(),blocks=Math.ceil(positive.length/32);
  for(let a=0;a<67;a++)for(let d=1;a+3*d<67;d++){
    let left=0n,near=0;
    for(let j=0;j<4;j++){const s=a+j*d;if(s<45)left|=1n<<BigInt(s);else near|=2**(s-45);}
    if(!near)continue;
    if(!cache.has(near)){
      const arr=new Uint32Array(blocks);
      for(let i=0;i<positive.length;i++)if((positive[i]&near)===near)arr[i>>>5]|=1<<(i&31);
      cache.set(near,arr);
    }
    lines.push([left,near]);
  }
  let incidences=0,nodes=0,rejectedInclusions=0;
  const pop=n=>{let k=0;for(;n;n&=n-1)k++;return k;};
  for(const w of lefts){
    const left=BigInt(w),masks=new Set(lines.filter(([l])=>(l&left)===l).map(x=>x[1]));
    const rules=Array.from({length:22},()=>[]),bad=new Uint32Array(blocks);
    for(const m of masks){
      const b=m&-m;rules[31-Math.clz32(b)].push(m^b);
      const col=cache.get(m);
      for(let j=0;j<blocks;j++)bad[j]|=col[j];
    }
    for(let i=0;i<22;i++){
      const minimal=[];
      for(const m of rules[i].sort((a,b)=>pop(a)-pop(b))){
        if(!minimal.some(t=>(t&m)===t))minimal.push(m);
      }
      rules[i]=minimal;
    }
    const viaWalk=[];
    function walk(id,j,mask){
      nodes++;
      if(!id)return;
      if(j<0){if(id!==1)throw Error('unfinished leaf');viaWalk.push(mask);return;}
      const [no,yes]=children(id,j);
      if(no)walk(no,j-1,mask);
      if(yes){
        if(rules[j].some(p=>(p&mask)===p))rejectedInclusions++;
        else walk(yes,j-1,mask+2**j);
      }
    }
    walk(root,21,0);
    let i=0;
    for(let j=0;j<blocks;j++)for(let v=(~bad[j])>>>0;v;v=(v&(v-1))>>>0){
      const k=32*j+31-Math.clz32(v&-v);
      if(k<positive.length&&viaWalk[i++]!==positive[k])throw Error('disagreement at left '+w);
    }
    if(i!==viaWalk.length)throw Error('walk has extra entries');
    incidences+=i;
  }
  return {lefts:lefts.length,incidences,nodes,rejectedInclusions};
}
