export function shelfTemplates(maxSide,rowsWanted=3,maxPanels=8) {
 const result=new Map();
 for(let s=2;s<=maxSide;s+=2){
  const rows=[];
  for(let h=1;h<s;h++)for(let m=1;m<=maxPanels;m++){
   const twice=s-m*(h-1);
   if(twice<0||twice>2*m||twice%2)continue;
   const b=twice/2,a=m-b;if(h===1&&a)continue;
   rows.push({h,a,b});
  }
  function build(start,need,depth,chosen){
   if(!depth){if(need)return;const n=new Map();
    for(const {h,a,b}of chosen){if(a)n.set(h-1,(n.get(h-1)??0)+a);if(b)n.set(h,(n.get(h)??0)+b);}
    const labels=[...n].sort((a,b)=>a[0]-b[0]),key=labels.map(r=>r.join(':')).join(',');
    if(!result.has(key))result.set(key,{s,rows:chosen.map(r=>[r.h,r.a,r.b]),labels});
    return;
   }
   for(let i=start;i<rows.length;i++){const r=rows[i];if(r.h*depth>need)break;
     chosen.push(r);build(i,need-r.h,depth-1,chosen);chosen.pop();
   }
  }
  build(0,s,rowsWanted,[]);
 }
 return [...result.values()];
}

export function chooseShelfRules(templates,rules,cap,settings={}) {
 const required=new Map(),groups=new Map(),optionCache=new Map(),stats=[];
 for(const template of templates)for(const [k,n]of template.labels)required.set(k,Math.max(n,required.get(k)??0));
 for(const [k,h]of rules){
  if(!required.has(k))continue;
  const m=BigInt('0x'+h);if(m>>BigInt(cap))continue;
  if(!groups.has(k))groups.set(k,[]);
  groups.get(k).push({mask:m,index:h,low:Number(m&0xffffffffn)|0});
 }
 for(const [k,max]of required){
  const candidates=(groups.get(k)??[]).slice();
  if(k<=cap){const m=1n<<BigInt(k-1);candidates.unshift({mask:m,low:Number(m&0xffffffffn)|0,index:null});}
  const banks=new Map(),ids=[],high=0xffffffffn;
  function grow(next,mask){
   if(ids.length){
    if(!banks.has(ids.length))banks.set(ids.length,new Map());
    const bank=banks.get(ids.length);if(!bank.has(mask))bank.set(mask,{mask,low:Number(mask&high)|0,ids:ids.slice()});
   }
   if(ids.length>=max)return;
   for(let j=0;j<next.length;j++){
     const c=next[j],sub=next.slice(j+1).filter(t=>!(c.low&t.low)&&!(c.mask&t.mask));
     ids.push(c.index);grow(sub,mask|c.mask);ids.pop();
   }
  }
  grow(candidates,0n);
  for(const [n,set]of banks)optionCache.set(k+':'+n,[...set.values()]);
  stats.push([k,candidates.length,[...banks].map(([n,s])=>[n,s.size])]);
 }
 const results=new Map(),tests=[];
 for(let i=0;i<templates.length;i++){
  const g=templates[i],parts=g.labels.map(([k,n])=>[k,optionCache.get(k+':'+n)??[]]).sort((a,b)=>a[1].length-b[1].length);
  let visits=0,leaves=0,capped=false;const chosen=[];
  function join(j,m,low){
   if(visits>=(settings.visitsPerTemplate??Infinity)){capped=true;return;}
   visits++;
   if(j===parts.length){leaves++;const h=m.toString(16);if(!results.has(h))results.set(h,[h,g.s,i,chosen.map(c=>[c[0],c[1].slice()])]);return;}
   const [parent,opts]=parts[j];
   for(const e of opts){if((low&e.low)||(m&e.mask))continue;
    chosen.push([parent,e.ids]);join(j+1,m|e.mask,low|e.low);chosen.pop();if(capped)return;}
  }
  join(0,0n,0);tests.push([i,visits,leaves,capped]);
 }
 return {stats,tests,rows:[...results.values()]};
}
