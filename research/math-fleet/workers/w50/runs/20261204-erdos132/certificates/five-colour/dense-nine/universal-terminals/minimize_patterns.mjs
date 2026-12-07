import { readFileSync } from 'node:fs';
import { createHash } from 'node:crypto';
const [models, universal] = process.argv.slice(2);
function read(path,digest) {
  const b=readFileSync(path);
  if(createHash('sha256').update(b).digest('hex')!==digest) throw Error('Unexpected input '+path);
  return b.toString('utf8');
}
function smallerSupport(raw,terminals) {
 const rows=raw.trim().split(/\n/).map(s=>s.split(/\s+/));
 const F=[new Map,new Map,new Map,new Map,new Map,new Map,new Map]; for(const [id,f,n,w] of rows)if(f==='F'&&+n<=6)F[n].set(w,+id);
 const sparse=terminals.filter(t=>t.witness.kind==='missing-six'), hits=sparse.map(()=>new Map); let pending=sparse.map((_,i)=>i);
 function index(a,b){if(a>b)[a,b]=[b,a];return a*(17-a)/2+b-a-1}
 for(let n=4;n<=6;n++){
  const coords=[],E=[]; for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)E.push([a,b]);
  function all(s,mask){if(s.length===n){coords.push([s,E.map(([a,b])=>index(s[a],s[b]))]);return;}for(let j=0;j<9;j++)if(!(mask&1<<j))all([...s,j],mask|1<<j);}
  all([],0);
  for(const i of pending){
   const w=[...sparse[i].word].map(Number);
   for(const [sites,slots] of coords) {
    let names=[-1,-1,-1,-1,-1],colours=[],s='';
    for(const j of slots){const c=w[j];if(names[c]<0){names[c]=colours.length;colours.push(c)}if(colours.length>4)break;s+=names[c]}
    if(s.length!==slots.length)continue;const id=F[n].get(s);if(id===undefined||hits[i].has(id))continue;
    for(let c=0;c<5&&colours.length<4;c++)if(!colours.includes(c))colours.push(c);
    hits[i].set(id,{kind:'forbidden-catalogue',sites,pattern:s,colours,id,n});
   }
  }
  pending=pending.filter(i=>hits[i].size===0);
 }
 if(pending.length)throw Error('Incomplete');
 const us=new Map;hits.forEach((h,i)=>{for(const id of h.keys())us.set(id,(us.get(id)??0n)|1n<<BigInt(i))});
 const all=(1n<<BigInt(hits.length))-1n;
 const masks=[...us].filter(([id,mask])=>![...us].some(([j,m])=>j!==id&&(mask&m)===mask&&(mask!==m||j<id)));
 function pop(x){let c=0;while(x){x&=x-1n;c++}return c}
 let best=[],done=0n;while(done!==all){const sorted=masks.slice().sort((a,b)=>pop(b[1]&~done)-pop(a[1]&~done));best.push(sorted[0][0]);done|=sorted[0][1];}
 let nodes=0;
 function cover(mask,choice){nodes++;if(mask===all){best=choice;return}if(choice.length+1>=best.length){if(choice.length+1===best.length&&masks.some(([_,m])=>(mask|m)===all))return;return}
  const missing=all&~mask,most=Math.max(...masks.map(([_,m])=>pop(m&missing)));
  if(choice.length+Math.ceil(pop(missing)/most)>=best.length)return;
  let small;for(let i=0;i<hits.length;i++)if((missing>>BigInt(i)&1n)===1n){
    const v=masks.filter(([_,m])=>(m>>BigInt(i)&1n)===1n).sort((a,b)=>pop(b[1]&missing)-pop(a[1]&missing));
    if(!small||v.length<small.length)small=v;
  }
  for(const [k,m] of small)cover(mask|m,[...choice,k]);
 }
 cover(0n,[]);
 if(best.reduce((a,k)=>a|us.get(k),0n)!==all)throw Error('bad cover');
 const memo=new Map(sparse.map((t,i)=>[t.word,best.map(k=>hits[i].get(k)).find(Boolean)]));
 return {ids:best,choices:hits.map(x=>[...x.keys()].sort((a,b)=>a-b)),nodes,terminals:terminals.map(t=>({...t,witness:memo.get(t.word)??t.witness}))};
}
const modelsText=read(models,'896a69a6ea5656afd626777fe93ea8d0ee627d71abfeddba020c6e11465fce4e');
const complete=JSON.parse(read(universal,'847cb1ef9d9997d5b716bf545b1e3e3d466684508d49eacafd07b663f7cc6282'));
process.stdout.write(JSON.stringify(smallerSupport(modelsText,complete.balanced_terminals),null,2)+'\n');
