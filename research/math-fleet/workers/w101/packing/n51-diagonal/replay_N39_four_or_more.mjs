// From this directory run: node replay_N39_frontier.mjs > /tmp/n39-front.json
// Then: node replay_N39_four_or_more.mjs /tmp/n39-front.json
import fs from 'node:fs';
import {classifyPairList} from './classify_residual_pairs.mjs';
import {sideMasks,globalLines} from './inventory_area_and_scan.mjs';
import {eventBox} from './fixed_oblong_event_box.mjs';
const read = file => JSON.parse(fs.readFileSync(file,'utf8'));
const exact=(p,s)=>{if(!p)throw Error(s);};
const front=read(process.argv[2]);
exact(front.groups===843 && front.positives.length===0,'area frontier');
const low=new Map();
function add(side,mask) { if (!low.has(side)) low.set(side,new Set()); low.get(side).add(BigInt(mask)); }
const unbounded=read('unbounded-eight-complete.json');
for(const {side,mask} of [...unbounded.seven_masks,...unbounded.eight_masks])add(side,mask);
for(const name of ['nine-oblongs-through36.txt','nine-oblongs-largest37-38.txt','nine-oblongs-maximum39.txt']) {
  for(const line of fs.readFileSync(name,'utf8').split('\n')) if(line.startsWith('witness ')){
    const [,h,s]=line.split(' '); add(Number(s),BigInt('0x'+h));
  }
}
const receipt=read('N39-four-or-more-complete.json');
let probed=0,scanned=0,visits=0,pos=0;
const triedSides=new Set();
for(const start of [42,44,46]) for(const [s,c,q,n,yes,partial] of read('N39-10-label-four-board-'+start+'.json').rows){
  exact(!triedSides.has(s) && !partial.length,'duplicated or partial ten-tile side'); triedSides.add(s);
  probed+=c;scanned+=q;visits+=n;pos+=yes.length;
  for(const [hex,coords] of yes){
    const grid=new Uint8Array(s*s);let mask=0n;
    for(const [k,x,y,w,h] of coords){
      exact(k>=1&&k<=39&&Math.abs(w-h)===1&&Math.min(w,h)===k,'tile');
      exact(x>=0&&y>=0&&x+w<=s&&y+h<=s,'bounds');
      const bit=1n<<BigInt(k-1);exact((bit&mask)===0n,'repeated');mask|=bit;
      for(let i=x;i<x+w;i++)for(let j=y;j<y+h;j++)exact(grid[j*s+i]++===0,'overlap');
    }
    exact(coords.length===10&&grid.every(x=>x===1)&&mask===BigInt('0x'+hex),'certificate');add(s,mask);
  }
}
exact(triedSides.size===44&&probed===2414689&&scanned===609659&&visits===124208934&&pos===65,'ten-tile ledger');
const pairs=new Map;let openTriples=0,direct=0;
function enroll(mask,sides,path,orig){const hex=mask.toString(16),key=hex+':'+sides.join(',');if(!pairs.has(key))pairs.set(key,[hex,sides,path,orig]);}
for(const [h,sides,removed,original] of front.records){if(original.length<4)continue;
  exact(original.length===4,'a five-board tuple survived');const unused=BigInt('0x'+h);
  if(sides.length===2){direct++;enroll(unused,sides,removed,original);continue;}
  openTriples++;exact(sides.length===3&&removed.length===1&&unused.toString(2).replace(/0/g,'').length<=32,'three-board bound');
  for(const s of new Set(sides))for(const m of low.get(s)||[])if((m&unused)===m){
    const next=sides.slice(); next.splice(next.indexOf(s),1);enroll(unused^m,next,[...removed,[s,m.toString(16)]],original);
  }
}
exact(openTriples===530&&direct===10&&pairs.size===receipt.distinctFinalPairsAcrossSources,'expected pair count');
const result=classifyPairList([...pairs.values()],500000,sideMasks,globalLines,eventBox);
exact(result.solutions.length===0&&result.rows.every(r=>!r[6].length&&!r[7].length),'unfinished or positive residual pair');
console.log(JSON.stringify({N:39,sideTuplesIncludingAllBoardCounts:front.groups,fourOrFiveAreaTuples:823,fourOrMoreSolutions:0,geometryPairs:pairs.size,tenTileInventoriesScanned:scanned}));
