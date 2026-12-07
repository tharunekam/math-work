export function reachTarget(initial,allowed,rules){
 const choices=new Map(),memo=new Map(),bit=k=>1n<<BigInt(k-1);
 const ks=m=>{let out=[];for(let k=1;m;m>>=1n,k++)if(m&1n)out.push(k);return out;};
 const source=ks(initial),upper=Math.max(...source);
 for(const [k,h]of rules){if(k>upper)continue;if(!choices.has(k))choices.set(k,[]);choices.get(k).push([h,ks(BigInt('0x'+h))]);}
 let tests=0,joins=0;
 function options(k){
  if(memo.has(k))return memo.get(k);const opt=new Map();if(allowed&bit(k))opt.set(bit(k).toString(16),k);
  for(const [rule,sub]of choices.get(k)??[]){tests++;const sets=sub.map(v=>options(v));
   if(sets.some(s=>!s.size))continue;const ord=sets.map((_,i)=>i).sort((a,b)=>sets[a].size-sets[b].size),trees=Array(sub.length);
   function combine(j,m){if(j===ord.length){const h=m.toString(16);if(!opt.has(h))opt.set(h,[k,rule,trees.slice()]);return;}
    const i=ord[j];for(const [hex,tree]of sets[i]){const val=BigInt('0x'+hex);joins++;if(val&m)continue;trees[i]=tree;combine(j+1,val|m);}}
   combine(0,0n);
  }memo.set(k,opt);return opt;
 }
 const set=source.map(k=>options(k)),without=source.filter((_,i)=>!set[i].size),ord=source.map((_,i)=>i).sort((a,b)=>set[a].size-set[b].size);let hits=[];const final=new Map();
 if(!without.length){const trees=Array(source.length);function join(j,used){if(j===ord.length){const hex=used.toString(16);if(!final.has(hex))final.set(hex,trees.slice());return;}const i=ord[j];for(const [m,t]of set[i]){const b=BigInt('0x'+m);joins++;if(b&used)continue;trees[i]=t;join(j+1,used|b);}}join(0,0n);}
 return {without,source,optionSizes:set.map(s=>s.size),tests,joins,hits:[...final]};
}
