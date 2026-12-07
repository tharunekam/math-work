export function refineAnchors(first,second,ruleRows,options={}){
 const occupied0=0n,bit=k=>1n<<BigInt(k-1),labels=m=>{const ks=[];for(let k=1;m;m>>=1n,k++)if(m&1n)ks.push(k);return ks;};
 const v=[...first.map(k=>[k,0]),...second.map(k=>[k,1])].sort((a,b)=>a[0]-b[0]);if(new Set(v.map(x=>x[0])).size!==v.length)throw Error("initial anchors overlap");
 const rules=new Map(),area=k=>k*(k+1);
 for(const [k,hex]of ruleRows){if(k>Math.max(...v.map(r=>r[0])))continue;const m=BigInt("0x"+hex),ks=labels(m);if(!ks.length||ks.at(-1)>=k||ks.reduce((s,a)=>s+area(a),0)!==area(k))throw Error("invalid decreasing rule");
   if(!rules.has(k))rules.set(k,[]);rules.get(k).push({m,ks,hex});}
 const memo=new Map(),max=options.limit??2000000;
 let expanded=0,branches=0,limited=false,maxConsumption=0;const outputs=new Map();
 function expansions(k,blocked){
   const relevant=blocked&((bit(k)<<1n)-1n),key=k+":"+relevant.toString(16);if(memo.has(key))return memo.get(key);
   if(++expanded>max){limited=true;return [];}const choices=new Map();
   if(!(bit(k)&blocked))choices.set(bit(k).toString(16),{mask:bit(k),tree:k});
   for(const row of rules.get(k)??[]){
     const targets=row.ks,path=[];
     function take(j,taken){if(limited)return;if(j===targets.length){const h=taken.toString(16);if(!choices.has(h))choices.set(h,{mask:taken,tree:[k,row.hex,path.slice()]});return;}
       for(const option of expansions(targets[j],blocked|taken)){if(limited)break;path.push(option.tree);take(j+1,taken|option.mask);path.pop();}}
     take(0,0n);
   }
   const result=[...choices.values()];if(!limited)memo.set(key,result);return result;
 }
 const stack=[],visited=new Set();
 function build(j,a,b){
   if(limited)return;if(++branches>max){limited=true;return;}
   const key=j+":"+a.toString(16)+":"+b.toString(16);if(visited.has(key))return;visited.add(key);
   if(j===v.length){const count=labels(a|b).length;maxConsumption=Math.max(maxConsumption,count);
    outputs.set(key,{a:a.toString(16),b:b.toString(16),count,changes:stack.filter(x=>Array.isArray(x[1])).map(x=>[x[0],x[1]])});return;}
   const [k,owner]=v[j];for(const opt of expansions(k,a|b)){stack.push([owner,opt.tree]);build(j+1,owner===0?a|opt.mask:a,owner===1?b|opt.mask:b);stack.pop();if(limited)break;}
 }build(0,occupied0,occupied0);
 return{limited,expanded,branches,maxConsumption,outputs:[...outputs.values()]};
}
