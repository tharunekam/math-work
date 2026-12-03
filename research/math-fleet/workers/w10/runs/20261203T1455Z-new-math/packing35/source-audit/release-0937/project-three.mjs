import fs from 'node:fs';
const stride=64;
const encode=(x,y)=>stride*y+x;
const decode=c=>[c%stride,Math.floor(c/stride)];
const transpose=c=>encode(Math.floor(c/stride),c%stride);
const canonical=(p)=>p.map(transpose).sort((a,b)=>a-b);
const compare=(a,b)=>{for(let i=0;i<a.length;i++){if(a[i]!==b[i])return a[i]-b[i];}return 0;};

function makeOracle(k) {
  const w=k+2, area=w*w, coverBy=Array.from({length:area},()=>[]), tiles=[], required=[];
  for(let y=0;y<k;y++)for(let x=0;x<k;x++)required.push(w*y+x);
  required.sort((a,b)=>Math.max(a%w,Math.floor(a/w))-Math.max(b%w,Math.floor(b/w)));
  for(let y=0;y<k;y++)for(let x=0;x<k;x++)for(const sideRow of [0,2])for(const sideColumn of [0,2]){
    const cells=[];
    for(let dy=0;dy<3;dy++)for(let dx=0;dx<3;dx++)if(dy===sideRow||dx===sideColumn)cells.push((y+dy)*w+x+dx);
    if(!cells.some(c=>c%w<k&&Math.floor(c/w)<k))continue;
    const id=tiles.length;tiles.push(cells);
    for(const c of cells)coverBy[c].push(id);
  }
  const initial=Int16Array.from(coverBy,list=>list.length), occupied=new Uint8Array(area),
        blocked=new Uint8Array(tiles.length), choices=new Int16Array(area);
  function occupy(c,d){
    occupied[c]+=d;
    for(const i of coverBy[c]){
      const old=blocked[i];blocked[i]+=d;
      if(old===0||blocked[i]===0)for(const e of tiles[i])choices[e]-=d;
    }
  }
  let calls=0,max=0;
  function search(){
    calls++;
    let best=-1,min=40;
    for(const c of required)if(!occupied[c]){
      if(choices[c]===0)return false;
      if(choices[c]<min){min=choices[c];best=c;}
    }
    if(best<0)return true;
    for(const tile of coverBy[best])if(!blocked[tile]){
      for(const c of tiles[tile])occupy(c,1);
      if(search())return true;
      for(const c of tiles[tile])occupy(c,-1);
    }
    return false;
  }
  return {
    exact(holes){
      occupied.fill(0);blocked.fill(0);choices.set(initial);calls=0;
      for(const h of holes){const [x,y]=decode(h);occupy(y*w+x,1);}
      const result=search();max=Math.max(max,calls);return result;
    },
    maxNodes(){return max;}
  };
}

const upto=Number(process.argv[2]||15),begin=Number(process.argv[3]||0),cap=Number(process.argv[4]||0);
const suffix=k=>cap&&k>cap?'-in-'+cap:'';
let states=begin?JSON.parse(fs.readFileSync('projections-'+begin+suffix(begin)+'.json')):[[]];
let old=begin;
const widths=[...new Set([3,5,7,9,11,13,15,17,19,21,23,25,27,29,31,upto])].sort((a,b)=>a-b);
for(const k of widths.filter(k=>k<=upto&&k>old)){
  const oracle=makeOracle(k), ring=[];
  for(let y=0;y<k;y++)for(let x=0;x<k;x++)
    if((x>=old||y>=old)&&(!cap||(x<cap&&y<cap)))ring.push(encode(x,y));
  const next=[],hist=[0,0,0,0];
  let checked=0;
  function generate(prev,extra,start){
    const holes=[...prev,...extra].sort((a,b)=>a-b);
    const mate=canonical(holes),cmp=compare(holes,mate);
    if(cmp<=0){
      checked++;
      if(oracle.exact(holes)){
        next.push(holes);hist[holes.length]++;
        if(cmp<0){next.push(mate);hist[holes.length]++;}
      }
    }
    if(holes.length===3)return;
    for(let i=start;i<ring.length;i++){extra.push(ring[i]);generate(prev,extra,i+1);extra.pop();}
  }
  for(const prev of states)generate(prev,[],0);
  states=next;old=k;
  const parities={};const layers={};
  for(const p of states)if(p.length===3){
    let rm=0,cm=0;let m9=0;
    for(const h of p){const [x,y]=decode(h);cm^=1<<(x%3);rm^=1<<(y%3);if(x<9&&y<9)m9++;}
    const key=rm+','+cm;parities[key]=(parities[key]||0)+1;
    const layerKey=m9+';'+key;layers[layerKey]=(layers[layerKey]||0)+1;
  }
  const result={k,checked,byNumber:hist,maxNodes:oracle.maxNodes(),parities,layers};
  console.log(k,checked,hist.join(','),oracle.maxNodes(),Object.keys(parities).length);
  fs.writeFileSync('projections-'+k+suffix(k)+'.json',JSON.stringify(states));
  fs.writeFileSync('summary-'+k+suffix(k)+'.json',JSON.stringify(result,null,2)+'\n');
}
