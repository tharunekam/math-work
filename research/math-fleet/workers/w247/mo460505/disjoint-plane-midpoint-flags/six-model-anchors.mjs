import {readFileSync} from 'node:fs';
import {resolve} from 'node:path';
const root=process.argv[2];
function read(path){return JSON.parse(readFileSync(resolve(root,path),'utf8'));}
function develop(base,permutations){
 const blocks=new Map;
 for(const p of permutations)for(const b of base){const r=b.map(x=>p[x]).sort((a,b)=>a-b);blocks.set(r.join(),r);}
 return [...blocks.values()];
}
function models(){
 const raw=read('historical-bases.json'),labels=Array.from({length:66},(_,i)=>i);
 const zagG=Array.from({length:13},(_,g)=>labels.map(x=>x===0?0:1+13*Math.floor((x-1)/13)+(x-1+g)%13));
 const bhrG=Array.from({length:20},(_,g)=>labels.map(x=>x<60?20*Math.floor(x/20)+10*((Math.floor((x%20)/10)+Math.floor(g/10))%2)+(x%10+g%10)%10:x<65?60+(x-60+g)%5:65));
 const out=raw.zagreb.map((z,i)=>({name:'Zagreb '+(i+1),B:develop(z,zagG),gens:[zagG[1]],weightHoles:false}));
 out.push({name:'BHR',B:develop(raw.bhr,bhrG),gens:[bhrG[1],bhrG[10]],weightHoles:true});
 for(const [name,file] of [['A4','direction-design-1.json'],['V4','klein-four-design.json']]){
  const x=read('../new-direction-designs/'+file);out.push({name,B:x.blocks,gens:x.generators,weightHoles:true});
 }
 return out;
}


for(const {name,B,gens} of models()){
  const keys=new Map(B.map((row,i)=>[[...row].sort((a,b)=>a-b).join(','),i]));
  if(B.length!==143||keys.size!==143)throw Error('wrong model size');
  const seen=new Set(), anchors=[];
  for(let i=0;i<B.length;i++){
    if(seen.has(i))continue;
    const orbit=[i];seen.add(i);
    for(let h=0;h<orbit.length;h++)for(const g of gens){
      const k=B[orbit[h]].map(x=>g[x]).sort((a,b)=>a-b).join(',');
      const j=keys.get(k);
      if(j===undefined)throw Error('invalid symmetry');
      if(!seen.has(j)){seen.add(j);orbit.push(j);}
    }
    anchors.push([i,orbit.length]);
  }
  console.log(name.replaceAll(' ','_'),anchors.length);
  for(const row of B)console.log(row.join(' '));
  for(const [idx,orbit] of anchors)console.log(idx,orbit);
}
