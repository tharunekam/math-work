import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {fileURLToPath} from 'node:url';
import {popcount} from './prefix_maxima.mjs';
import {exactCap23} from './raw_split.mjs';
import {matrixColumns} from './matrix_cover.mjs';
import {closeEarly} from './closed_thirteen.mjs';

function terminalScan(population,bank,capacity,found) {
  const limits=Array.from({length:46},(_,n)=>(1n<<BigInt(n))-1n);
  const lowerRules=Array.from({length:45},(_,j)=>{
    const rows=[];
    for(let d=1;j-d>=0&&j+2*d<45;d++)rows.push([(1n<<BigInt(j+d))|(1n<<BigInt(j+2*d)),1n<<BigInt(j-d)]);
    return rows;
  });
  let nodes=0,ops=0,unions=0,closedGeometry=0,closedRank=0,mandatory=0,largest=0;
  const histogram=Array.from({length:46},()=>[0,0]);
  function search(j,mask,occupied,bans,need,candidates){
    nodes++;largest=Math.max(largest,44-j);
    if(!candidates){closedGeometry++;histogram[44-j][0]++;return;}
    if(need===0){
      found(mask,candidates);return;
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
  return {left_demand:population,nodes,crossing_intersections:ops,internal_bans:unions,
    leaves_without_right:closedGeometry,leaves_below_left_demand:closedRank,banned_left_sites:mandatory,
    maximum_depth:largest,leaves_per_depth:histogram};
}
function terminalStats(goal,tails,cap){
  function mirror(w){let r=0;for(let j=0;j<23;j++)r|=((w>>>j)&1)<<(22-j);return r;}
  const bank=matrixColumns(tails.map(mirror)),counts=Array(23).fill(0),exact=Array(23).fill(0);
  let pairs=0,above=0,groups=0,largest=0,top=-1,example=null,seen=0n;
  const strict=[],earlyFull=(1n<<22n)-1n,bound=40-goal-12;
  function found(other,candidates){
    groups++;seen|=candidates;
    let opposite=0;for(let j=0;j<45;j++)if(Math.floor(other/2**j)%2)opposite+=2**(44-j);
    const right=BigInt(opposite)<<45n,hex=candidates.toString(16);
    for(let pos=0;pos<hex.length;pos++)for(let bits=parseInt(hex[hex.length-1-pos],16);bits;bits&=bits-1){
      const id=4*pos+31-Math.clz32(bits&-bits),t=tails[id],board=(BigInt(t)<<22n)|right;
      let excluded=0n;for(let d=1n;3n*d<90n;d++)excluded|=(board>>d)&(board>>(2n*d))&(board>>(3n*d));
      const avail=Number(earlyFull&~excluded),n=popcount(avail);
      counts[n]++;largest=Math.max(n,largest);pairs++;
      if(n>bound){
        const full=closeEarly(t,other);
        if(full.left_availability!==avail||full.early_maximum>bound)throw Error('incorrect early certificate');
        above++;exact[full.early_maximum]++;strict.push([t,other,avail,full.early_maximum,full.one_maximizer]);
      }
      if(n>=bound&&top<bound){
        const full=closeEarly(t,other);
        if(full.early_maximum>top){top=full.early_maximum;example=[t,other,full.one_maximizer];}
      }
    }
  }
  const countsTree=terminalScan(goal,bank,cap,found);
  if(seen!==bank.all)throw Error('missing a live central pattern');
  return {goal,tail_population:12,tail_patterns:tails.length,first:tails[0],last:tails.at(-1),opposite_options:groups,
    pairs,early_singleton_histogram:counts,maximum_available:largest,additional_checks:above,additional_exact_histogram:exact,
    strongest_witness_found:top>=0?[top,example]:null,critical_cases:strict,search:countsTree};
}
export function replay(goal,lane=0){
  assert([19,20].includes(goal));const lanes=goal===19?8:1;
  assert(Number.isInteger(lane)&&lane>=0&&lane<lanes);
  const src=name=>JSON.parse(readFileSync(new URL('matrix/'+name,import.meta.url)));
  const all=src('central-12-against-'+goal+'.json').eligible;
  const tails=all.slice(Math.floor(lane*all.length/lanes),Math.floor((lane+1)*all.length/lanes));
  const actual=terminalStats(goal,tails,exactCap23()),ref=src('closed-twelve.json');
  assert.deepEqual(actual,goal===19?ref.against19.parts[lane]:ref.against20);
  return {opposite_population:goal,patterns:tails.length,pairs:actual.pairs,additional_checks:actual.additional_checks};
}
if(process.argv[1]===fileURLToPath(import.meta.url))console.log(JSON.stringify(replay(Number(process.argv[2]),Number(process.argv[3]||0))));
