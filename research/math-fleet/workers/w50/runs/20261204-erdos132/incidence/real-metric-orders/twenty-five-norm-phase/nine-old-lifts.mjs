import {readFileSync} from 'node:fs';
import {build,search} from './seventeen-digit-lifts.mjs';

// Test the fifteen representative digits of each of the four rich parents.
const mod=x=>(x%5+5)%5, V=Array.from({length:25},(_,i)=>i);
const multiply=(a,b)=>mod((a%5)*(b%5)-2*(a/5|0)*(b/5|0))+5*mod((a%5)*(b/5|0)+(a/5|0)*(b%5));
const norm=a=>mod((a%5)**2+2*(a/5|0)**2);
const subtract=(a,b)=>mod(a%5-b%5)+5*mod((a/5|0)-(b/5|0));
function check(row,mode) {
  const one=row.T[1], inv=V.find(x=>multiply(one,x)===1);
  const T=row.T.map(x=>multiply(x,inv)), support=new Set([...row.T,...row.S].map(x=>multiply(x,inv)));
  const B=[0,...[1,2,3,4].map(h=>row.B[mod(h*norm(one))])], table=build(mode);
  const twoHueDoubles=new Set();
  for(let i=0;i<T.length;i++)for(let j=0;j<i;j++){
    const h=norm(subtract(T[i],T[j]));if(B[h]===2)twoHueDoubles.add(h);
  }
  const options=[[],[],[],[],[]], broad={palettes:0,nodes:0}, feasible=[];
  for(let h=1;h<=4;h++)for(let mask=1;mask<32;mask++){
    const P=[0,1,2,3,4].filter(i=>mask&(1<<i)).map(i=>h+5*i);
    if(P.length===B[h]&&(h!==1||P.includes(1)))options[h].push(P);
  }
  for(const a of options[1])for(const b of options[2])for(const c of options[3])for(const d of options[4]){
    const palette=[...a,...b,...c,...d];broad.palettes++;
    const points=search(table,mode,palette,'any',broad,15,null,support);
    if(points){
      for(let i=0;i<points.length;i++)for(let j=0;j<i;j++)
        if(!palette.includes(table[points[i]][points[j]]))throw Error('invalid broad witness');
      feasible.push({palette,points});
    }
  }
  const refined={palettes:0,nodes:0,survivors:0}, checked=new Set();
  for(const {palette} of feasible){
    if(mode!=='tangent'||twoHueDoubles.size!==1)throw Error('unexpected surviving branch');
    const [bank]=twoHueDoubles;
    for(const x of palette.filter(t=>t%5===bank && (bank!==1||t===1))){
      const actual=palette.filter(t=>t%5!==bank||t===x),key=actual.join(',');
      if(checked.has(key))continue;checked.add(key);refined.palettes++;
      if(search(table,mode,actual,'any',refined,15,null,support))refined.survivors++;
    }
  }
  if(refined.survivors)throw Error('surviving tangent');
  return {T,B,support:[...support],mode,twoHueDoubles:[...twoHueDoubles],broad,feasible,refined};
}
const rows=JSON.parse(readFileSync(new URL('./rich-small-palettes.json',import.meta.url),'utf8')).nine.flatMap(x=>x.examples);
if(rows.length!==4)throw Error('four original candidates required');
console.log(JSON.stringify(rows.flatMap(row=>['ring','tangent'].map(mode=>check(row,mode))),null,2));
