/** Classify every physical central support of a given size and certify one
 * ordinary 45-site witness for every attainable case. */
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {fileURLToPath} from 'node:url';
import {physicalWords} from '../census/physical_words.mjs';
import {popcount} from './prefix_maxima.mjs';
import {exactCap23} from './raw_split.mjs';
import {matrixColumns} from './matrix_cover.mjs';
function feasiblePatterns(population,bank,capacity) {
  const limits=Array.from({length:46},(_,n)=>(1n<<BigInt(n))-1n);
  const lowerRules=Array.from({length:45},(_,j)=>{
    const rows=[];
    for(let d=1;j-d>=0&&j+2*d<45;d++)rows.push([(1n<<BigInt(j+d))|(1n<<BigInt(j+2*d)),1n<<BigInt(j-d)]);
    return rows;
  });
  let nodes=0,ops=0,unions=0,closedGeometry=0,closedRank=0,mandatory=0,largest=0,seen=0n;const witnesses=[];
  const histogram=Array.from({length:46},()=>[0,0]);
  function search(j,mask,occupied,bans,need,candidates){
    nodes++;largest=Math.max(largest,44-j);
    candidates &= ~seen;
    if(!candidates){closedGeometry++;histogram[44-j][0]++;return;}
    if(need===0){
      witnesses.push([mask,candidates.toString(16)]);seen|=candidates;return;
    }
    const available=limits[j+1]&~bans;
    let room;
    if(j<23)room=capacity[Number(available)];
    else{const n=j+1-23;room=capacity[Number(available&limits[n])]+capacity[Number(available>>BigInt(n))];}
    if(room<need){closedRank++;histogram[44-j][1]++;return;}
    const bit=1n<<BigInt(j);
    search(j-1,mask,occupied,bans,need,candidates);
    if(!(bans&bit)){
      const next=mask+2**j,lo=next|0,hi=Math.floor(next/2**32),selected=occupied|bit;
      let survive=candidates,blocked=bans;
      for(const [l,h,bad] of bank.rules[j])if((l&lo)===l&&(h&hi)===h){
        ops++;survive&=~bad;if(!survive)break;
      }
      if(survive)for(const [prior,below] of lowerRules[j])if((selected&prior)===prior){blocked|=below;unions++;}
      search(j-1,next,selected,blocked,need-1,survive);
    }else mandatory++;
  }
  search(44,0,0n,0n,population,bank.all);
  return {reached:seen,witnesses,left_demand:population,nodes,crossing_intersections:ops,internal_bans:unions,
    leaves_without_right:closedGeometry,leaves_below_left_demand:closedRank,banned_left_sites:mandatory,
    maximum_depth:largest,leaves_per_depth:histogram};
}
function compressPatterns(t) {
  const tails=[...t.excluded,...t.eligible].sort((a,b)=>a-b),seen=new Set(),witnesses=[];
  const allowed=new Set(t.eligible);
  function reverse23(w){let r=0;for(let j=0;j<23;j++)r|=((w>>>j)&1)<<(22-j);return r;}
  for(const [w,encoded] of t.witness_groups){
    const ids=[];
    if(popcount(w|0)+popcount(Math.floor(w/2**32))!==t.opposite_goal)throw Error('wrong physical population');
    for(let pos=0;pos<encoded.length;pos++){
      let nibble=parseInt(encoded[encoded.length-1-pos],16);
      while(nibble){const low=nibble&-nibble,id=4*pos+31-Math.clz32(low);nibble^=low;
        const tail=tails[id];
        if(!allowed.has(tail)||seen.has(tail))throw Error('unrecognised or repeated positive witness');
        const board=BigInt(w)|(BigInt(reverse23(tail))<<45n);
        for(let d=1n;3n*d<90n;d++)if(board&(board>>d)&(board>>(2n*d))&(board>>(3n*d)))throw Error('untrue witness');
        ids.push(tail);seen.add(tail);
      }
    }
    if(!ids.length)throw Error('empty witness group');
    witnesses.push([w,ids]);
  }
  if(seen.size!==allowed.size)throw Error('missing positive witness');
  const {witness_groups,...rest}=t;
  return {...rest,witnesses};
}

export function replay(k,goal) {
  assert([12,13,14].includes(k) && [19,20].includes(goal));
  const tails=[];
  for(let w=0;w<2**23;w++){
    if(popcount(w)!==k)continue;
    let free=true;for(let d=1;3*d<23;d++)if(w&(w>>>d)&(w>>>(2*d))&(w>>>(3*d))){free=false;break;}
    if(free)tails.push(w);
  }
  const pool=tails.map(w=>{let r=0;for(let j=0;j<23;j++)r|=((w>>>j)&1)<<(22-j);return r;});
  const result=feasiblePatterns(goal,matrixColumns(pool),exactCap23());
  const excluded=[],eligible=[];
  for(let i=0;i<tails.length;i++)(((result.reached>>BigInt(i))&1n)?eligible:excluded).push(tails[i]);
  const absent=new Set(excluded),counts={};
  for(const p of [21,22]){let n=0;physicalWords(p,w=>{if(absent.has(Math.floor(w/2**22)))n++;});counts[p]=n;}
  const actual=compressPatterns({tail_population:k,opposite_goal:goal,source_masks:tails.length,excluded,eligible,
    covered_left21:counts[21],covered_left22:counts[22],witness_groups:result.witnesses,
    states:result.nodes,cross_updates:result.crossing_intersections});
  const expected=JSON.parse(readFileSync(new URL('matrix/central-'+k+'-against-'+goal+'.json',import.meta.url)));
  assert.deepEqual(actual,expected);
  return {excluded:excluded.length,eligible:eligible.length,physical:counts,states:result.nodes};
}
export {feasiblePatterns};
if(process.argv[1]===fileURLToPath(import.meta.url))console.log(JSON.stringify(replay(Number(process.argv[2]),Number(process.argv[3]))));
