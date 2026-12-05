import {readFileSync} from 'node:fs';
import {testFamilies} from '../uniform-thirteen/check.mjs';
const words=name=>readFileSync(new URL(name,import.meta.url),'utf8').trim().split(/\s+/);
const dense=[[275,8],[274,280]].map(([e,count])=>{
  const input=words('ordinary'+e+'.txt');const r=testFamilies(input,15,626);
  if(r.counts[e]!==count||r.hits.length)throw Error('dense roster');return r;
});
for(let e=0;e<=220;e++){const b=e<=218?506:505;if(6*b+e>3254)throw Error('fourteen affine bound');}
if(Math.floor(15*3254/78)!==625)throw Error('deletion bound');
const arc=(i,j)=>(Math.floor(i/5)+1)%3===Math.floor(j/5);
const accepted=(i,j,k)=>[[i,j,k],[j,k,i],[k,i,j]].every(([a,b,c])=>
  !(arc(a,b)&&arc(a,c))&&(arc(a,b)||arc(b,a)||arc(a,c)||arc(c,a)));
let ordered=0,ordinary=0,arcs=0;
for(let i=0;i<15;i++)for(let j=0;j<15;j++){
  arcs+=+arc(i,j);
  for(let k=0;k<15;k++){
    const edge=accepted(i,j,k);ordered+=+edge;if(i<j&&j<k&&edge)ordinary++;
    for(let l=0;l<15;l++)if(edge&&accepted(i,j,l)&&accepted(i,k,l)&&accepted(j,k,l))throw Error('forbidden quadruple');
  }
}
if(ordered!==1875||ordinary!==275||arcs!==75)throw Error('balanced template');
console.log(JSON.stringify({dense,ordinary,arcs,ordered,quadruples:15**4,upper:625,maximum:'5/9'}));
