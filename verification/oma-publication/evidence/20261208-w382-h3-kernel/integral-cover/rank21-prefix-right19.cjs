function exactCaps(end, supplied=[]) {
  const rows=supplied.length?supplied.slice():[{n:0,cap:0,witness:0,states:0}];
  for(let n=rows.length;n<=end;n++) {
    const target=rows[n-1].cap+1;
    const blockers=Array.from({length:n},(_,i)=>{
      const low=[],high=[];
      for(let d=1;3*d<=i;d++){
        let l=0,h=0;for(let t=1;t<=3;t++){let j=i-t*d;if(j<32)l|=1<<j;else h|=1<<(j-32);}
        low.push(l);high.push(h);
      }
      return[low,high];
    });
    let states=0,hit=null;
    function visit(i,need,low,high) {
      states++;
      if(need===0){hit=(low>>>0)+(high>>>0)*2**32;return true;}
      if(i>=n||(i>0&&rows[n-i].cap<need))return false;
      const [lm,hm]=blockers[i];
      let ok=true;
      for(let j=0;j<lm.length;j++)if((low&lm[j])===lm[j]&&(high&hm[j])===hm[j]){ok=false;break;}
      if(ok&&visit(i+1,need-1,i<32?low|(1<<i):low,i<32?high:high|(1<<(i-32))))return true;
      return visit(i+1,need,low,high);
    }
    const yes=visit(0,target,0,0);
    rows.push({n,cap:yes?target:target-1,witness:yes?hit:rows[n-1].witness,states});
  }
  return rows;
}

function fastEnumerateHalf(span,rank,caps,visitMask,settings={}) {
 if(span>53)throw Error("unrepresentable board");const loN=Math.min(32,span),hiN=Math.max(0,span-32);
 const fullLow=loN===32?-1:(1<<loN)-1,fullHigh=(1<<hiN)-1;
 const prefixWidth = settings.prefixWidth ?? 0;
 const prefixBits = settings.prefixBits ?? 0;
 if(prefixWidth > 30 || prefixWidth > span || prefixBits < 0 || prefixBits >= 2**prefixWidth) throw Error("bad enumeration prefix");
 const powLo=Array.from({length:span},(_,i)=>i<32?1<<i:0),powHi=Array.from({length:span},(_,i)=>i>=32?1<<(i-32):0);
 const rules=Array.from({length:span},(_,i)=>{
   const list=[];for(let d=1;2*d<=i&&i+d<span;d++)list.push([powLo[i-d]|powLo[i-2*d],powHi[i-d]|powHi[i-2*d],powLo[i+d],powHi[i+d]]);
   return list;
 });
 const tileWidth=settings.tileWidth??15,mask=(1<<tileWidth)-1;
 const tile=new Uint8Array(1<<tileWidth);
 function pop(x){x-=x>>>1&0x55555555;x=(x&0x33333333)+(x>>>2&0x33333333);return Math.imul((x+(x>>>4))&0x0f0f0f0f,0x01010101)>>>24;}
 for(let x=1;x<tile.length;x++){let fallback=0;for(let d=1;3*d<tileWidth;d++){const z=x&(x>>>d)&(x>>>(2*d))&(x>>>(3*d));if(z){let t=z&-z;fallback=Math.max(tile[x^t],tile[x^(t<<d)],tile[x^(t<<(2*d))],tile[x^(t<<(3*d))]);break;}}tile[x]=fallback||pop(x);}
 const pieces=[];for(const start of settings.offsets??[0,5,10]){const parts=[];let i=0;if(start>0){parts.push([0,(1<<start)-1]);i=start;}for(;i<span;i+=tileWidth)parts.push([i,mask]);pieces.push(parts);}
 function slice(lo,hi,i){if(i===0)return lo;if(i<32)return (lo>>>i)|(hi<<(32-i));return hi>>>(i-32);}
 function search(need,a,b,lo,hi) {
   states++;
   if((prefixBits & ~lo & ~a) !== 0) return;
   if(!need){if((lo & (2**prefixWidth-1)) !== prefixBits) return;visitMask((lo>>>0)+(hi>>>0)*2**32);count++;return;}
   if(!(a||b))return;
   const i=a?31-Math.clz32(a&-a):63-Math.clz32(b&-b);
   if(caps[span-i]<need||pop(a)+pop(b)<need)return;
   for(const group of pieces){let bound=0;for(const [j,m] of group)bound+=tile[slice(a,b,j)&m];if(bound<need)return;}
   a&=~powLo[i];b&=~powHi[i];
   if(i >= prefixWidth || !(prefixBits & powLo[i])) search(need,a,b,lo,hi);
   if(i < prefixWidth && !(prefixBits & powLo[i])) return;
   for(const [l,h,bl,bh] of rules[i])if((lo&l)===l&&(hi&h)===h){a&=~bl;b&=~bh;}
   search(need-1,a,b,lo|powLo[i],hi|powHi[i]);
 }
 let states=0,count=0;search(rank,fullLow,fullHigh,0,0);return{span,rank,states,count,tile_width:tileWidth,offsets:settings.offsets??[0,5,10]};
}

function dynamicRightHalf(word, caps, options={}) {
  const n=90,start=45;
  const yes=new Uint8Array(n);
  for(let i=0;i<start;i++)yes[i]=Math.floor(word/2**i)%2;
  let banned=new Uint8Array(n);
  for(let i=start;i<n;i++)for(let d=1;3*d<=i;d++)if(yes[i-d]&&yes[i-2*d]&&yes[i-3*d]){banned[i]=1;break;}
  const update=options.update??Array.from({length:n},(_,x)=>{
    const rules=[];
    for(let y=Math.max(start,x+1);y<n;y++)for(let d=1;3*d<=y;d++){
      const positions=[y-d,y-2*d,y-3*d],index=positions.indexOf(x);
      if(index>=0){positions.splice(index,1);rules.push([y,...positions]);}
    }
    return rules;
  });
  function bounds(from,banned){
    const upper=new Uint8Array(n+1);
    for(let i=n-1;i>=from;i--){
      upper[i]=upper[i+1]+(banned[i]?0:1);
      if(!banned[i])for(const len of [4,7,12,14,16,18,20,22,24,26,29]){
        if(i+len>n)break;
        upper[i]=Math.min(upper[i],caps[len]+upper[i+len]);
      }
    }
    return upper;
  }
  let nodes=0,branches=0,rootBound;
  function visit(i,k,forbidden,upper){
    nodes++;
    if(k===0)return true;
    while(i<n&&forbidden[i])i++;
    if(upper[i]<k)return false;
    branches++;
    if(visit(i+1,k,forbidden,upper))return true;
    yes[i]=1;
    const child=forbidden.slice();
    let changed=false;
    for(const [j,a,b] of update[i])if(!child[j]&&yes[a]&&yes[b]){child[j]=1;changed=true;}
    const outcome=visit(i+1,k-1,child,changed?bounds(i+1,child):upper);
    yes[i]=0;
    return outcome;
  }
  const upper=bounds(45,banned);
  rootBound=upper[45];const feasible=visit(45,options.need??18,banned,upper);
  return {word,feasible,nodes,branches,rootBound};
}

const family = Number(process.argv[2]);
if (!Number.isInteger(family) || family < 0 || family >= 64) throw new Error("pass a six-bit prefix 0..63");
const spanCaps = exactCaps(45).map(row => row.cap);
const forcing = Array.from({length: 90}, (_, site) => {
  const rules = [];
  for (let d=1; 2*d<=site && site+d<90; d++) rules.push([site+d, site-d, site-2*d]);
  return rules;
});
const count = {prefix: family, rank: 21, right_target: 20, boards: 0, states: 0, root_closures: 0, maximum: 0, heaviest: null};
const enumeration = fastEnumerateHalf(45, 21, spanCaps, word => {
  const result = dynamicRightHalf(word, spanCaps, {need: 20, update: forcing});
  if (result.feasible) throw new Error("rank-20 counterexample for left word " + word);
  count.boards++;
  count.states += result.nodes;
  count.root_closures += Number(result.nodes === 1);
  if (result.nodes > count.maximum) { count.maximum = result.nodes; count.heaviest = word; }
}, {prefixWidth: 6, prefixBits: family});
console.log(JSON.stringify({count, enumeration}, null, 2));
