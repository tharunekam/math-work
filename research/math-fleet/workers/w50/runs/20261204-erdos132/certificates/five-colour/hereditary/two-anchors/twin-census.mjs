import fs from 'node:fs';

const models=JSON.parse(fs.readFileSync(process.argv[2], 'utf8'));
const level=models[9];
const histogram=Array(8).fill(0);
const four=[];
let checked=0;
const possible=(w)=>w.join('')==='012323'||w.join('')==='012324';
function permutations(xs){
  if(xs.length===0)return [[]];
  return xs.flatMap(a=>permutations(xs.filter(b=>b!==a)).map(p=>[a,...p]));
}
for(const [id,w] of level){
  const at=(i,j)=>{const a=Math.min(i,j),b=Math.max(i,j);return w[a*(17-a)/2+b-a-1];};
  for(let i=0;i<9;i++)for(let j=i+1;j<9;j++){
    const common=Array.from({length:9},(_,k)=>k).filter(k=>k!==i&&k!==j&&at(i,k)===at(j,k));
    histogram[common.length]++;
    if(common.length<4)continue;
    if(common.length!==4)throw Error('unexpected number of common colours');
    for(const v of permutations(common)){
      const palette=new Map(),signature=[];
      for(let a=0;a<4;a++)for(let b=a+1;b<4;b++){
        const hue=at(v[a],v[b]);
        if(!palette.has(hue))palette.set(hue,palette.size);
        signature.push(palette.get(hue));
      }
      if(possible(signature))throw Error('two distinct outside sites share this admissible four-anchor signature');
      checked++;
    }
    four.push({id,sites:[i,j],common});
  }
}
if(level.length!==57||histogram.reduce((x,y)=>x+y)!==2052||four.length!==32||checked!==768)
  throw Error('incomplete census');
console.log(JSON.stringify({charts:level.length,pairs:2052,commonHistogram:histogram,four,checkedOrderedExceptionalFrames:checked},null,2));
