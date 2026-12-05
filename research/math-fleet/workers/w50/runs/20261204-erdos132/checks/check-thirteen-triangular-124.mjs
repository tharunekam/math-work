import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';

const root = new URL('../receipts/thirteen-word-orbits/',import.meta.url);
const representatives = readFileSync(new URL('representatives.tsv',root),'utf8').trimEnd().split(/\r?\n/).slice(1);
const inventory = JSON.parse(readFileSync(new URL('triangular-rigidity-and-diameter.json',root),'utf8'));
const record = inventory.unfixed_at_diameter_at_most_13;
assert.equal(record.length,1);
const id=Number(record[0].rep);
assert.equal(id,124);
const sites=record[0].shape.split(';').map(p=>p.split(',').map(Number));
const [ri,,,rare,word] = representatives[id].split('\t');
assert.equal(+ri,id);assert.equal(+rare,5);
let packed=BigInt(word);
const wordMatrix=Array.from({length:13},()=>Array(13).fill(-1));
for(let i=0;i<13;i++)for(let j=i+1;j<13;j++){
  wordMatrix[i][j]=wordMatrix[j][i]=Number(packed&7n);packed>>=3n;
}
assert.equal(packed,0n);
function latticeDistance(a,b) {
  const u=a[0]-b[0],v=a[1]-b[1];return u*u+u*v+v*v;
}
const squared=sites.map(p=>sites.map(q=>latticeDistance(p,q)));
const colors=[...new Set(squared.flat().filter(x=>x>0))].sort((a,b)=>a-b);
function signatures(mat,label) {
  return mat.map(row=>row.filter(x=>x===label).length).sort((a,b)=>a-b).join(',');
}
const allowed=Array.from({length:7},(_,c)=>colors.filter(d=>signatures(wordMatrix,c)===signatures(squared,d)));
let paletteTrials=0,completeMaps=0;const witnesses=[];
function searchPalette(map) {
  if(map.length!==7){
    for(const d of allowed[map.length])if(!map.includes(d))searchPalette([...map,d]);
    return;
  }
  paletteTrials++;
  const choices=wordMatrix.map(row=>sites.map((_,j)=>j).filter(j=>map.every((d,c)=>
    row.filter(e=>e===c).length===squared[j].filter(e=>e===d).length)));
  const order=Array.from({length:13},(_,i)=>i).sort((i,j)=>choices[i].length-choices[j].length);
  const assignment=Array(13).fill(-1);
  function vertices(n){
    if(n===13){
      completeMaps++;
      for(let i=0;i<13;i++)for(let j=i+1;j<13;j++)
        assert.equal(squared[assignment[i]][assignment[j]],map[wordMatrix[i][j]]);
      witnesses.push({palette:[...map],vertex_map:[...assignment]});return;
    }
    const i=order[n];
    for(const j of choices[i])if(!assignment.includes(j)&&assignment.every((v,k)=>v===-1||squared[v][j]===map[wordMatrix[k][i]])){
      assignment[i]=j;vertices(n+1);assignment[i]=-1;
    }
  }
  vertices(0);
}
searchPalette([]);
assert(witnesses.length>0);
const palettes=[...new Set(witnesses.map(w=>w.palette.join(',')))];
assert.deepEqual(palettes,['3,1,4,7,9,12,13']);
const first=witnesses[0];
console.log(JSON.stringify({orbit:id,original_word:word,rare:+rare,palette_permutations_after_degree_filter:paletteTrials,
  exact_vertex_bijections:completeMaps,edge_identities_verified:78*completeMaps,distinct_palettes:palettes,
  target_coordinates:sites,original_site_to_target:first.vertex_map,
  coordinates_in_original_order:first.vertex_map.map(i=>sites[i])},null,2));
