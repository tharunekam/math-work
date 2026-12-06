import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {fileURLToPath} from 'node:url';
import {popcount} from './prefix_maxima.mjs';
import {exactCap23} from './raw_split.mjs';
import {matrixColumns} from './matrix_cover.mjs';

function enumeratePairs(population,bank,capacity) {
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
function closeEarly(tail,opposite) {
  let right=0;for(let j=0;j<45;j++)if(Math.floor(opposite/2**j)%2)right+=2**(44-j);
  const fixed=(BigInt(tail)<<22n)|(BigInt(right)<<45n);
  for(let d=1n;3n*d<90n;d++)if(fixed&(fixed>>d)&(fixed>>(2n*d))&(fixed>>(3n*d)))throw Error('illegal fixed part');
  const rules=[];
  for(let a=0;a<22;a++)for(let d=1;a+3*d<90;d++){
    const sites=[a,a+d,a+2*d,a+3*d];
    let needed=0,active=true;
    for(const j of sites){if(j<22)needed|=1<<j;else if(!(fixed&(1n<<BigInt(j)))){active=false;break;}}
    if(active)rules.push([a,d,needed]);
  }
  rules.sort((a,b)=>popcount(a[2])-popcount(b[2])||a[2]-b[2]||a[0]-b[0]||a[1]-b[1]);
  const minimal=[];for(const x of rules)if(!minimal.some(row=>(row[2]&x[2])===row[2]))minimal.push(x);
  let available=2**22-1;for(const [, ,m] of minimal)if((m&(m-1))===0)available^=m;
  const rest=minimal.filter(x=>popcount(x[2])>1);
  let top=0,attaining=0,first=0,checks=0;
  for(let word=available;;word=(word-1)&available){
    checks++;const k=popcount(word);
    if(k>=top && rest.every(x=>(word&x[2])!==x[2])){
      if(k>top){top=k;attaining=0;first=word;}
      attaining++;
    }
    if(!word)break;
  }
  return {tail,opposite,left_availability:available,early_maximum:top,attaining,one_maximizer:first,
    checked_submasks:checks,rows:minimal};
}

export {closeEarly};
export function replay(goal){
  assert([19,20].includes(goal));
  const read=name=>JSON.parse(readFileSync(new URL('matrix/'+name,import.meta.url)));
  const previous=read('central-13-against-'+goal+'.json'),tails=previous.eligible;
  function mirror(w){let r=0;for(let j=0;j<23;j++)r|=((w>>>j)&1)<<(22-j);return r;}
  const result=enumeratePairs(goal,matrixColumns(tails.map(mirror)),exactCap23());
  const pairs=[];
  for(const [left,hex] of result.witnesses){const bits=BigInt('0x'+hex);
    for(let i=0;i<tails.length;i++)if((bits>>BigInt(i))&1n)pairs.push([tails[i],left]);}
  pairs.sort((x,y)=>x[0]-y[0]||x[1]-y[1]);
  const cases=pairs.map(([t,w])=>closeEarly(t,w)),histogram={};
  for(const c of cases)histogram[c.early_maximum]=(histogram[c.early_maximum]||0)+1;
  const verified={tail_population:13,opposite_population:goal,opposite_words:result.witnesses.length,
    source_states:result.nodes,pair_count:pairs.length,histogram,early_submasks:cases.reduce((a,c)=>a+c.checked_submasks,0),cases};
  assert.deepEqual(verified,read('closed-thirteen-'+goal+'.json'));
  return {pairs:pairs.length,maximum_early:Math.max(...cases.map(c=>c.early_maximum)),early_submasks:verified.early_submasks};
}
if(process.argv[1]===fileURLToPath(import.meta.url))console.log(JSON.stringify(replay(Number(process.argv[2]))));
