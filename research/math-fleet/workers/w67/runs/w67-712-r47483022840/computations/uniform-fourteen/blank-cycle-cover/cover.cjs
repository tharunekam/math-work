function cycleObstructions(g){
  const n=g.length,lim=1<<n,pc=new Uint8Array(lim);for(let i=1;i<lim;i++)pc[i]=pc[i>>1]+(i&1);
  const triangles=[],cycles=[];for(let s=1;s<lim;s++){if(pc[s]<3)continue;let ok=true;
    for(let m=s;m;m&=m-1){const i=31-Math.clz32(m&-m);if(pc[g[i]&s]!==2){ok=false;break;}}
    if(!ok)continue;let seen=0,w=s&-s;while(w){seen|=w;let more=0;for(let m=w;m;m&=m-1)more|=g[31-Math.clz32(m&-m)];w=more&s&~seen;}
    if(seen===s)(pc[s]===3?triangles:cycles).push(s);
  }
  for(let i=0;i<triangles.length;i++)for(let j=0;j<i;j++)cycles.push(triangles[i]|triangles[j]);
  const sorted=[...new Set(cycles)].sort((a,b)=>pc[a]-pc[b]||a-b);
  const minimal=[];for(const s of sorted)if(!minimal.some(t=>(s&t)===t))minimal.push(s);
  return minimal;
}
function hitBound(ms,n,k){
 const m=ms.length,full=(1n<<BigInt(m))-1n,pc=x=>{let c=0;for(;x;x&=x-1n)c++;return c;};
 const cols=new Map();for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++){const t=(1<<a)|(1<<b)|(1<<c);let cover=0n;ms.forEach((s,i)=>{if((s&t)===t)cover|=1n<<BigInt(i);});if(cover&&!cols.has(cover))cols.set(cover,t);}
 const max=[...cols.keys()].sort((a,b)=>pc(b)-pc(a)).filter((c,i,all)=>!all.slice(0,i).some(b=>(c&b)===c));
 const by=ms.map((s,i)=>max.filter(v=>(v>>BigInt(i))&1n));
 const memo=new Map(),pick=[];let nodes=0;
 function branch(rest,left){
  nodes++;if(!rest)return true;if(!left)return false;
  if((memo.get(rest)||0)>=left)return false;
  let best=null,demands=0,available=rest;
  for(let i=0;i<m;i++)if(rest>>BigInt(i)&1n){
    const row=by[i];if(best===null||row.length<best.length)best=row;
    if(available>>BigInt(i)&1n){demands++;for(const col of row)available&=~col;}
  }
  if(demands>left){memo.set(rest,left);return false;}
  const list=best.map(col=>[col,pc(col&rest)]).sort((a,b)=>b[1]-a[1]);
  for(const [col] of list){pick.push(cols.get(col));if(branch(rest&~col,left-1))return true;pick.pop();}
  memo.set(rest,left);return false;
 }
 const fit=branch(full,k);return {fit,triples:fit?pick:[],nodes};
}
if(require.main===module){const input=require('../remaining-defects/cubic14.json').graphs; const result=input.map(g=>{const sets=cycleObstructions(g);return [5,6].map(k=>hitBound(sets,14,k));});if(result.some(r=>r[0].fit)||result.filter(r=>r[1].fit).length!==76)throw Error('cover replay');console.log(JSON.stringify(result));}
module.exports={cycleObstructions,hitBound};
