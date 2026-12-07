'use strict';
const {system,grow,rootLayer,outsideLayer}=require('./restoration.cjs');
const {lattice,unbits,registry}=require('./physical.cjs');
const {coloured}=require('./refinements.cjs');
function run(packed){
  const groups=Array.from({length:14},(_,i)=>i<5?0:i<10?1:2);
  let word='';
  for(let i=0;i<14;i++)for(let j=i+1;j<14;j++)for(let k=j+1;k<14;k++){
    const f=[0,0,0];for(const x of [i,j,k])f[groups[x]]++;
    word+=f.every(x=>x===1)||f.some((v,t)=>v===2&&f[(t+1)%3]===1)?'1':'0';
  }
  const layer=rootLayer([word]),reps=new Map();
  for(const[_,r,x,y,links]of layer.rows)for(const link of links){
    const key=[groups[r],...[groups[x],groups[y]].sort()].join(',');
    if(!reps.has(key))reps.set(key,{r,x,y,word:grow(word,link,14),n:0});
    reps.get(key).n++;
  }
  if(layer.counts.positive!==60||reps.size!==2||[...reps.values()].some(f=>f.n!==30))throw Error('cyclic orbit coverage');
  const K=lattice(16),reg=registry(K),parts=[],terminal=[];
  function checked(w,n,mark,size){
    const k=lattice(n),original=Uint8Array.from(w,Number),ord=mark.concat(Array.from({length:n},(_,i)=>i).filter(i=>!mark.includes(i)));
    const v=Uint8Array.from(k.points,([a,b,c])=>original[k.index[1<<ord[a]|1<<ord[b]|1<<ord[c]]]);
    if(v.reduce((a,b)=>a+b)!==size||v.some((b,i)=>b&&k.other[i].some(f=>f.every(j=>v[j]))))throw Error('physical edge check failed');
    let degree=0;for(let i=2;i<n;i++)degree+=v[k.index[3|1<<i]];if(degree!==11)throw Error('wrong marked pair degree');return v;
  }
  for(const [key,f]of reps){
    checked(f.word,15,[f.r,14],272);
    const ex=outsideLayer(f.word,f.r,14),classIds=[];
    for(const link of ex.records){
      const w=checked(grow(f.word,link,15),16,[f.r,14],334),[fresh,id]=reg.insert(w);
      const r=coloured(K,w);if(r.flag)throw Error('terminal extension survives');
      classIds.push(id);terminal.push({id,profiles:r.counts.profiles,rows:r.counts.rows});
    }
    parts.push({key,root:f.r,nonneighbours:[f.x,f.y],word:f.word,groups:ex.groups,counts:ex.counts,classIds});
  }
  if(reg.words.length!==20)throw Error('marked class count');
  const expected=unbits(packed,560),matched=new Set;
  for(const w of expected){const v=checked(w,16,[14,15],334),[fresh,id]=reg.insert(v);if(fresh||matched.has(id))throw Error('frozen physical-word divergence');matched.add(id);}
  if(matched.size!==20||terminal.length!==38)throw Error('incomplete row replay');
  return {first:layer.counts,parts,terminal,classes:matched.size};
}
module.exports={run};
