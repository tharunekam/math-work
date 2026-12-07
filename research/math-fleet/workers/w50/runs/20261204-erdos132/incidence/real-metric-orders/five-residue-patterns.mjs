import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {join} from 'node:path';
function fiveResiduePatterns(words) {
  const e=[];for(let i=0;i<8;i++)for(let j=i+1;j<8;j++)e.push([i,j]);
  const rows=[];
  for(let i=0;i<words.length;i++) {
    const w=words[i];if(Math.max(...w)!==3)continue;
    const lengths=[];
    for(let hue=0;hue<4;hue++){
      const pairs=e.filter((_,k)=>w[k]===hue),vertices=new Set(pairs.flat()).size;
      if(pairs.length===3&&vertices===6)throw Error('three-edge matching');
      lengths.push({pairs:pairs.length,vertices});
    }
    rows.push({pattern:i,hues:lengths});
  }
  if(words.length!==1565||rows.length!==14)throw Error('source coverage mismatch');
  return {sourcePatterns:words.length,fourLabelPatterns:rows.length,threeEdgeMatchings:0,rows};
}
const bytes=readFileSync(join(process.argv[2],'certificates/L8.json'));
const id=createHash('sha1').update('blob '+bytes.length+String.fromCharCode(0)).update(bytes).digest('hex');
if(id!=='809cfc07fe0d00eb76d8014f479d848981466b1a')throw Error('L8 source mismatch');
console.log(JSON.stringify(fiveResiduePatterns(JSON.parse(bytes).patterns),null,2));
