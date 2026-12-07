function screenTable(mul) {
  const encode=B=>B.reduce((a,x)=>32*a+x,0);
  const seen=new Set(), parts=[], center=[[],[],[]];
  for(let a=0;a<29;a++)for(let b=a+1;b<30;b++)for(let c=b+1;c<31;c++)for(let d=c+1;d<32;d++){
    const B=[a,b,c,d];if(seen.has(encode(B))) continue;
    const orbit=new Map();
    for(const row of mul) {
      const V=B.map(x=>row[x]).sort((p,q)=>p-q);orbit.set(encode(V),V);
    }
    const seenPairs=new Set(), neighbours=new Set();
    for(const [id,V] of orbit){
      if(seen.has(id))throw Error('overlapping translated orbit');seen.add(id);
      for(let i=0;i<4;i++)for(let j=i+1;j<4;j++){
        seenPairs.add(32*V[i]+V[j]);if(!V[i])neighbours.add(V[j]);
      }
    }
    if(seenPairs.size!==6*orbit.size)continue;
    if(16*neighbours.size!==seenPairs.size)throw Error('nonregular orbit');
    const k=[8,16,32].indexOf(orbit.size);if(k<0)throw Error('wrong stabilizer');
    center[k].push(parts.length);parts.push({base:B,orbit,mask:[...neighbours].reduce((acc,x)=>acc|(1<<x),0)});
  }
  if(seen.size!==35960)throw Error('incomplete four-subset partition');

  const chooseMemo=new Map();
  const weighted=center.map(ids=>{const m=new Map();for(const i of ids){const x=parts[i].mask;m.set(x,(m.get(x)||0)+1)}return [...m]});
  function countKind(k,start,n,available,tail){
    if(!n)return tail(available);
    const opts=weighted[k];if(n===1){let result=0;for(let j=start;j<opts.length;j++){const [m,q]=opts[j];if(!(m&available))result+=q*tail(m|available)}return result}
    let total=0;
    for(let j=start;j<=opts.length-n;j++){const [m,q]=opts[j];if(!(m&available))total+=q*countKind(k,j+1,n-1,m|available,tail)}
    return total;
  }
  const profiles={}, answer=()=>1;
  for(let a=0;a<=9;a++)for(let b=0;b<=4;b++)for(let c=0;c<=2;c++){
    if(a+2*b+4*c!==9)continue;
    const n=countKind(0,0,a,0,m=>countKind(1,0,b,m,q=>countKind(2,0,c,q,answer)));
    if(n)profiles[[a,b,c].join(',')]=n;
  }
  return {orbit_counts:center.map(row=>row.length),profiles,labelled_packings:Object.values(profiles).reduce((x,y)=>x+y,0)};
}
import {readFileSync} from 'node:fs';
const census=JSON.parse(readFileSync(process.argv[2],'utf8'));
const out=[];
for(const [i,T] of census.groups.entries()){
  if(T.some((row,x)=>row.some((v,y)=>v!==T[y][x])))out.push({group:i,...screenTable(T)});
}
console.log(JSON.stringify(out,null,2));
