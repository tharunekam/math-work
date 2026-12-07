export function minimalDiagram(sorted,limit=6000000){
  const dictionaries=Array.from({length:45},()=>new Map());
  let allocated=262144,used=2,lo=new Uint32Array(allocated),hi=lo.slice(),level=new Int8Array(allocated).fill(-1),
      min=new Uint8Array(allocated),max=min.slice(),card=new Uint32Array(allocated);
  min[0]=255;card[1]=1;
  function bigger(a,value=0){const v=new a.constructor(allocated);if(value)v.fill(value);v.set(a);return v;}
  function node(bit,a,b){
    if(!b)return a;
    const key=a*8388608+b,map=dictionaries[bit],exists=map.get(key);
    if(exists!==undefined)return exists;
    if(used>=limit||Math.max(a,b)>=8388608)throw Error('ZDD allocation limit '+used);
    if(used===allocated){allocated*=2;lo=bigger(lo);hi=bigger(hi);level=bigger(level,-1);min=bigger(min);max=bigger(max);card=bigger(card);}
    const i=used++;lo[i]=a;hi[i]=b;level[i]=bit;min[i]=Math.min(min[a],1+min[b]);max[i]=Math.max(max[a],1+max[b]);card[i]=card[a]+card[b];map.set(key,i);return i;
  }
  let masks=sorted.slice(),ids=new Uint32Array(masks.length).fill(1),size=masks.length;
  for(let i=1;i<size;i++)if(masks[i-1]>=masks[i])throw Error('source masks not in physical order');
  for(let bit=0;bit<45;bit++){let tail=0;
    for(let i=0;i<size;){const w=masks[i],p=Math.floor(w/2);let a=0,b=0;
      if(w%2===0){a=ids[i++];if(i<size&&masks[i]===w+1)b=ids[i++];}else b=ids[i++];
      masks[tail]=p;ids[tail++]=node(bit,a,b);}
    size=tail;
  }
  if(size!==1||card[ids[0]]!==sorted.length)throw Error('wrong source family');
  const root=ids[0],sourceNodes=used-2,minimum=new Uint32Array(used),hsize=1<<21,hmask=hsize-1;
  const ka=new Uint32Array(hsize),kb=ka.slice(),value=ka.slice(),kd=new Uint8Array(hsize);
  const stats={minimal:0,ns:0,equal:0,hits:0};
  function loc(a,b,kind){let v=Math.imul(a,0x9e3779b1)^Math.imul(b,0x85ebca6b)^kind;
    v=Math.imul(v^(v>>>16),0xc2b2ae35);return (v^(v>>>13))&hmask;}
  function diff(a,b){
    if(!a||a===b)return 0;if(!b||min[b]>max[a]||min[a]>max[b])return a;
    if(a===1)return min[b]===0?0:1;
    if(b===1){if(min[a]>0)return a;return node(level[a],diff(lo[a],1),hi[a]);}
    const h=loc(a,b,1);if(kd[h]===1&&ka[h]===a&&kb[h]===b){stats.hits++;return value[h];}
    stats.equal++;let v;const x=level[a],y=level[b];
    if(y>x)v=diff(a,lo[b]);else if(x>y)v=node(x,diff(lo[a],b),hi[a]);
    else v=node(x,diff(lo[a],lo[b]),diff(hi[a],hi[b]));
    kd[h]=1;ka[h]=a;kb[h]=b;value[h]=v;return v;
  }
  function noSupersets(a,b){
    if(!a||a===b||min[b]===0)return 0;if(!b||min[b]>max[a])return a;
    if(min[b]===max[a])return diff(a,b);
    if(a===1)return 1;
    const h=loc(a,b,2);if(kd[h]===2&&ka[h]===a&&kb[h]===b){stats.hits++;return value[h];}
    stats.ns++;let v;const x=level[a],y=level[b];
    if(y>x)v=noSupersets(a,lo[b]);
    else if(x>y)v=node(x,noSupersets(lo[a],b),noSupersets(hi[a],b));
    else v=node(x,noSupersets(lo[a],lo[b]),noSupersets(noSupersets(hi[a],lo[b]),hi[b]));
    kd[h]=2;ka[h]=a;kb[h]=b;value[h]=v;return v;
  }
  function minimal(a){
    if(a<2||min[a]===max[a])return a;
    if(min[a]===0)return 1;
    if(minimum[a])return minimum[a];stats.minimal++;
    const left=minimal(lo[a]),right=noSupersets(minimal(hi[a]),left);
    return minimum[a]=node(level[a],left,right);
  }
  const result=minimal(root);
  function words(){
    const all=new Float64Array(card[result]);let n=0;
    function visit(i,base){if(!i)return;if(i===1){all[n++]=base;return;}
      visit(lo[i],base);visit(hi[i],base+2**level[i]);}
    visit(result,0);if(n!==all.length)throw Error('lost minimal set');return all;
  }
  return {source:card[root],minimum:card[result],sourceNodes,allNodes:used-2,stats,words};
}
