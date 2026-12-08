import {orderedLeft,cap23} from "../../forty-attainers/physical.mjs";

function certificateFree(cap,cuts=3) {
  function compressEven(x) {
    x &= 0x55555555;
    x = (x | (x >>> 1)) & 0x33333333;
    x = (x | (x >>> 2)) & 0x0f0f0f0f;
    x = (x | (x >>> 4)) & 0x00ff00ff;
    return (x | (x >>> 8)) & 0xffff;
  }
  return (near,far)=>{
    if(cap[near]+cap[far]<=19)return true;
    if(cuts>=2&&cap[near+(far%2)*2**22]+cap[far>>>1]<=19)return true;
    return cuts>=3&&cap[compressEven(near)+2048*compressEven(far)]+
       cap[compressEven(near>>>1)+2048*compressEven(far>>>1)]<=19;
  };
}

function crossingRowPilot(words, cap, cut, depth, rule) {
  const nearMask=(1n<<22n)-1n, farMask=(1n<<23n)-1n, full=(1n<<90n)-1n;
  function blocked(w){let r=0n;for(let d=1n;d<=29n;d++){const a=w<<d,b=w>>d,c=a<<d,e=b>>d;r|=(a&c&(c<<d))|(b&e&(e>>d))|(a&b&e)|(a&c&b);}return r;}
  const allRows=[];
  for(let d=1;3*d<68;d++)for(let a=0;a<45&&a+3*d<68;a++){
    const points=[a,a+d,a+2*d,a+3*d];const left=points.filter(i=>i<45),right=points.filter(i=>i>=45).map(i=>2**(i-45));
    if(right.length===2||right.length===3)allRows.push([left,right,right.reduce((a,b)=>a+b,0)]);
  }
  const pow=Array.from({length:90},(_,i)=>1n<<BigInt(i));
  let queries=0, expansions=0, pairLeaves=0, nodes=0, roots=0, failures=0, maxNodes=0;
  for(const left of words) {
    const origin=BigInt(left), edges=allRows.filter(([a])=>a.every(j=>origin&pow[j]));
    const cache=new Map();
    function upper(b,lim,h){
      queries++;
      if(cap[b]<=lim)return true;if(!h||cap[b]>lim+h)return false;
      const key=(b*16+lim)*8+h;if(cache.has(key))return cache.get(key);
      let selected=null,score=-100000;
      for(const [left,bits,row] of edges)if((b&row)===row){
        let sum=0,m=99;for(const p of bits){const w=cap[b]-cap[b^p];sum+=w;m=Math.min(m,w);}
        const rating=m*12+sum*2-bits.length;
        if(rating>score){score=rating;selected=bits;}
      }
      if(selected===null){cache.set(key,false);return false;}
      expansions++;
      const good=selected.every(p=>upper(b^p,lim,h-1));
      cache.set(key,good);return good;
    }
    let cost=0;
    function go(on,board,r,e,o,h){
      nodes++;cost++;
      const a=Number((board>>45n)&nearMask),b=Number((board>>67n)&farMask);
      if(cut(a,b)){if(h===0)roots++;return true;}
      const pooled=a+(b%2)*4194304;
      if(rule!=='root'||h===0){
        if(upper(a,19-cap[b],depth)||upper(pooled,19-cap[b>>>1],depth)){pairLeaves++;if(!h)roots++;return true;}
      }
      let unknown=a&~Number((on>>45n)&nearMask),off=45;
      if(!unknown){unknown=b&~Number((on>>67n)&farMask);off=67;}
      if(!unknown)return false;
      const v=unknown&-unknown,p=off+31-Math.clz32(v),t=89-p,idx=BigInt(t),half=BigInt(t>>>1);
      const next=((r>>(idx+1n))&(((t&1)?o:e)>>(half+1n)))<<BigInt(p+1);
      return go(on,board&~pow[p],r,e,o,h+1)&&go(on|pow[p],board&~next,r|pow[t],(t&1)?e:e|pow[t>>>1],(t&1)?o|pow[t>>>1]:o,h+1);
    }
    let r=0n,e=0n,o=0n;for(let j=0;j<45;j++)if(origin&pow[j]){let t=89-j;r|=pow[t];if(t&1)o|=pow[t>>>1];else e|=pow[t>>>1];}
    if(!go(origin,full&~blocked(origin),r,e,o,0))failures++;maxNodes=Math.max(maxNodes,cost);
  }
  return {words:words.length,depth,rule,nodes,queries,expansions,pairLeaves,roots,failures,maxNodes};
}

const {catalog}=orderedLeft(21),cap=cap23(),cut=certificateFree(cap,3),words=[];
for(let i=0;i<127;i++){
  const start=Math.floor((i+0.49)*catalog.length/127);
  words.push(...catalog.subarray(start,start+24));
}
for(const [depth,rule] of [[0,"root"],[1,"all"],[2,"all"],[3,"all"],[4,"all"],[8,"root"],[10,"all"]])
  console.log(JSON.stringify(crossingRowPilot(words,cap,cut,depth,rule)));
