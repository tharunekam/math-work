/** Compute the sharp 68-site maximum using both 34+34 and 23+45 splits. */
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {fileURLToPath} from 'node:url';
import {exactCap23} from '../boundary/raw_split.mjs';
import {popcount} from '../boundary/prefix_maxima.mjs';

function enumerateHalf(width,minimum,cap) {
  const bins=Array.from({length:width+1},()=>[]),rows=Array.from({length:width},()=>[]);
  for(let j=0;j<width;j++)for(let d=1;2*d<=j&&j+d<width;d++)
    rows[j].push([2**(j-d)+2**(j-2*d),2**(j+d)]);
  // Split every mask into two unsigned words for physical sites up to 44.
  const small=rows.map(rs=>rs.map(([m,b])=>[m|0,Math.floor(m/2**32),b|0,Math.floor(b/2**32)]));
  let states=0;
  function visit(j,w,lo,hi,bl,bh,k) {
    states++;if(k+cap[width-j]<minimum)return;
    if(j===width){bins[k].push(w);return;}
    visit(j+1,w,lo,hi,bl,bh,k);
    const bit=2**j,l=bit|0,h=Math.floor(bit/2**32);
    if((bl&l)||(bh&h))return;
    const nl=lo|l,nh=hi|h;
    for(const [ml,mh,ob,oh] of small[j])if((ml&nl)===ml&&(mh&nh)===mh){bl|=ob;bh|=oh;}
    visit(j+1,w+bit,nl,nh,bl,bh,k+1);
  }
  visit(0,0,0,0,0,0,0);
  for(const b of bins)b.sort((a,c)=>a-c);
  return {states,bins};
}
function narrowColumns(words,half) {
  const span=Math.ceil(words.length/32);
  const columns=Array.from({length:half},()=>new Uint32Array(span));
  for(let i=0;i<words.length;i++){
    const mark=1<<(i&31),panel=i>>>5;
    let lo=words[i]|0,hi=Math.floor(words[i]/2**32);
    while(lo){const bit=lo&-lo;columns[31-Math.clz32(bit)][panel]|=mark;lo^=bit;}
    while(hi){const bit=hi&-hi;columns[32+31-Math.clz32(bit)][panel]|=mark;hi^=bit;}
  }
  function integer(a){let s='';for(let j=a.length-1;j>=0;j--)s+=a[j].toString(16).padStart(8,'0');return BigInt('0x'+(s||'0'));}
  const packed=columns.map(integer);
  const all=(1n<<BigInt(words.length))-1n;
  const rules=Array.from({length:half},()=>[]);
  for(let d=1;3*d<2*half;d++)for(let a=0;a<half&&a+3*d<2*half;a++){
    const row=[a,a+d,a+2*d,a+3*d];
    if(row[3]<half)continue;
    let lo=0,hi=0,bad=all;
    for(const j of row){
      if(j<Math.min(half,32))lo|=1<<j;
      else if(j<half)hi|=1<<(j-32);
      else bad&=packed[j-half];
    }
    if(bad)rules[a].push([lo,hi,bad]);
  }
  return {all,rules};
}

function narrowSearch(half,population,bank,capacity) {
  const limits=Array.from({length:half+1},(_,n)=>(1n<<BigInt(n))-1n);
  const lowerRules=Array.from({length:half},(_,j)=>{
    const rows=[];
    for(let d=1;j-d>=0&&j+2*d<half;d++)rows.push([(1n<<BigInt(j+d))|(1n<<BigInt(j+2*d)),1n<<BigInt(j-d)]);
    return rows;
  });
  let nodes=0,ops=0,unions=0,closedGeometry=0,closedRank=0,mandatory=0,largest=0;
  const histogram=Array.from({length:half+1},()=>[0,0]);
  function search(j,mask,occupied,bans,need,candidates){
    nodes++;largest=Math.max(largest,(half-1)-j);
    if(!candidates){closedGeometry++;histogram[(half-1)-j][0]++;return;}
    if(need===0){
      const rightId=(candidates&-candidates).toString(2).length-1;
      throw Error('feasible physical pair: '+mask+','+rightId);
    }
    const available=limits[j+1]&~bans;
    let room;
    if(j<23)room=capacity[Number(available)];
    else{const n=j+1-23;room=capacity[Number(available&limits[n])]+capacity[Number(available>>BigInt(n))];}
    if(room<need){closedRank++;histogram[(half-1)-j][1]++;return;}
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
  search(half-1,0,0n,0n,population,bank.all);
  return {left_demand:population,nodes,crossing_intersections:ops,internal_bans:unions,
    leaves_without_right:closedGeometry,leaves_below_left_demand:closedRank,banned_left_sites:mandatory,
    maximum_depth:largest,leaves_per_depth:histogram};
}
function smallFringe(width,word) {
  const full=width+45,fixed=BigInt(word)<<BigInt(width),low=(1n<<BigInt(width))-1n;
  let blocked=0n;for(let d=1n;3n*d<BigInt(full);d++)blocked|=(fixed>>d)&(fixed>>(2n*d))&(fixed>>(3n*d));
  const allowed=Number(low&~blocked),clauses=[];
  for(let a=0;a<width;a++)for(let d=1;a+3*d<full;d++){
    let need=0,good=true;
    for(let i=0;i<4;i++){const p=a+i*d;if(p<width){const bit=2**p;if(!(allowed&bit)){good=false;break;}need|=bit;}
      else if(!((fixed>>BigInt(p))&1n)){good=false;break;}}
    if(good)clauses.push([a,d,need]);
  }
  clauses.sort((a,b)=>popcount(a[2])-popcount(b[2])||a[2]-b[2]||a[0]-b[0]||a[1]-b[1]);
  const basis=[];for(const c of clauses)if(!basis.some(r=>(r[2]&c[2])===r[2]))basis.push(c);
  let max=0,one=0,count=0;
  for(let w=allowed;;w=(w-1)&allowed){const k=popcount(w);
    if(k>=max && basis.every(x=>(w&x[2])!==x[2])){if(k>max){max=k;one=w;count=0;}count++;}if(!w)break;}
  return {word,available:allowed,maximum:max,one_maximizer:one,attaining:count,rows:basis};
}

export function verify() {
  const read=path=>JSON.parse(readFileSync(new URL(path,import.meta.url)));
  const reference=read('exact-68.json'),caps=read('../checker/forward-capacities-45.json').capacities;
  const cap=exactCap23(),family=enumerateHalf(34,17,caps),out=[];
  assert.equal(family.states,reference.half_census_states);
  for(const k of [20,19,18,17]){
    const words=family.bins[k];const proof=narrowSearch(34,34-k,narrowColumns(words,34),cap);
    out.push({k,n:words.length,...proof});
  }
  assert(family.bins.slice(21).every(words=>!words.length));
  assert.deepEqual(out,reference.second_reconstruction);
  const word=BigInt(reference.witness_mask);
  const sites=Array.from({length:68},(_,j)=>j).filter(j=>!!(word&(1n<<BigInt(j)))).map(j=>j+1);
  assert.deepEqual(sites,reference.one_based_points);assert.equal(sites.length,33);
  for(let d=1n;3n*d<68n;d++)assert(!(word&(word>>d)&(word>>(2n*d))&(word>>(3n*d))));
  const dense=read('extreme-45-fringes.json');
  for(const k of [23,24]){
    const census=k===23?readFileSync(new URL('../search/odd-maxima23.tsv',import.meta.url),'utf8').trim().split('\n').map(s=>Number(s.split(' ')[0])).sort((a,b)=>a-b):[31804531573431,32608170874599];
    assert.deepEqual(census.map(w=>smallFringe(23,w)),dense[k].cases);
  }
  return {width:68,maximum:33,enumeration_states:family.states,opposite_states:out.reduce((a,r)=>a+r.nodes,0)};
}
if(process.argv[1]===fileURLToPath(import.meta.url))console.log(JSON.stringify(verify()));
