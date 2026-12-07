'use strict';
const {halfRows,columns,fixedTrie}=require('./enumerate.cjs');
const {makeContext,population}=require('./opposite.cjs');
const {speedWord,fastStats}=require('./fast-opposite.cjs');

function boundaryPatterns(){
  const out=[],free=x=>!(x&(x>>1)&(x>>2)&(x>>3));
  for(let l=0;l<64;l++)for(let r=0;r<64;r++){
    if(!free(l)||!free(r))continue;
    let good=true;
    for(const [width,cap] of [[90,39],[93,41],[94,42],[95,42]]){
      const outside=96-width;
      for(let j=0;j<=outside;j++){
        const left=l&((1<<j)-1),right=r&(63^((1<<(6-outside+j))-1));
        if(population(left)+population(right)<43-cap)good=false;
      }
    }
    if(good)out.push([l,r]);
  }
  return out;
}

const heads=[23,27,29,39,43,45,51,53,55,59];
function freeSmall(x,width){
  for(let d=1;3*d<width;d++)if(x&(x>>>d)&(x>>>(2*d))&(x>>>(3*d)))return false;
  return true;
}
function lane(x,p){let w=0;for(let i=p;i<6;i+=2)if(x&(1<<i))w|=1<<(i>>1);return w;}
function reverse6(x){let r=0;for(let i=0;i<6;i++)r=2*r+((x>>>i)&1);return r;}
const spre11=Array.from({length:2048},(_,x)=>{let w=0;for(let i=0;i<11;i++)if(x&(1<<i))w+=2**(2*i);return w;});
function spread(x){return spre11[x&2047]+2**22*spre11[(x>>>11)&2047]+2**44*(x>>>22);}
function halves51(centre,size,emit){
  const hist=Array(64).fill(0),byEven=[];
  for(let even=Math.max(0,size-13);even<=Math.min(14,size);even++){
    const bins=[0,1].map(p=>{
      const width=23-p, fixed=lane(centre,1-p)<<width;
      const allowed=new Set(heads.map(h=>lane(h,p)));
      return halfRows(width,p?size-even:even).filter(w=>allowed.has(w&7)&&freeSmall(w|fixed,width+3));
    });
    if(!bins[0].length||!bins[1].length)continue;
    const fixed=Number(bins[0].length>bins[1].length),moving=1-fixed,a=bins[fixed],b=bins[moving];
    const cols=columns(b,23-moving),full=(1n<<BigInt(b.length))-1n;
    const groups=Array.from({length:8},(_,q)=>{let v=full;for(let i=0;i<3;i++)v&=q&(1<<i)?cols[i]:~cols[i];return v;});
    const allowed=Array.from({length:8},(_,q)=>heads.reduce((v,h)=>lane(h,fixed)===q?v|groups[lane(h,moving)]:v,0n));
    const guards=new Map();let initial=full,count=0;
    for(let d=1;3*d<51;d+=2)for(let a=0;a+3*d<51;a++){
      let need=0,bad=full,absent=false;
      for(let k=a;k<=a+3*d;k+=d){
        if(k>=45){if(!(centre&(1<<(k-45))))absent=true;}
        else if(k%2===fixed)need|=1<<(k>>1);else bad&=cols[k>>1];
      }
      if(absent)continue;
      if(!need)initial&=~bad;else guards.set(need,(guards.get(need)||0n)|bad);
    }
    const conditions=[...guards];
    function visit(t,prev,live){
      const w=t.word;
      for(const [q,bad] of conditions)if((w&q)===q&&(prev&q)!==q){live&=~bad;if(!live)return;}
      if(t.a){visit(t.a,w,live);visit(t.b,w,live);return;}
      const hex=(live&allowed[w&7]).toString(16), fw=spread(w)*2**fixed;
      for(let i=hex.length,off=0;i>0;i-=8,off+=32){
        let bits=parseInt(hex.slice(Math.max(0,i-8),i),16)>>>0;
        while(bits){const j=off+31-Math.clz32(bits&-bits);bits=(bits&(bits-1))>>>0;
          const word=fw+spread(b[j])*2**moving;hist[word%64]++;count++;if(emit)emit(word);}
      }
    }
    if(initial)visit(fixedTrie(a),0,initial);
    byEven.push([even,count]);
  }
  return {centre,size,byEven,heads:hist.map((n,h)=>[h,n]).filter(x=>x[1]),total:hist.reduce((a,b)=>a+b,0)};
}

const full17=(1<<17)-1;
function endCap(tail){
  const fixed=tail<<17,cap=new Uint8Array(full17+1);
  for(let mask=1;mask<=full17;mask++){
    let hit=0;const all=mask|fixed;
    for(let d=1;3*d<23;d++){
      const x=all&(all>>>d)&(all>>>(2*d))&(all>>>(3*d));
      if(x){const q=x&-x;hit=(q|(q<<d)|(q<<(2*d))|(q<<(3*d)))&full17;break;}
    }
    if(!hit){cap[mask]=population(mask);continue;}
    for(let v=hit;v;v&=v-1)cap[mask]=Math.max(cap[mask],cap[mask^(v&-v)]);
  }
  return cap;
}
function context96(centre,tail,capacity,knownFarCapacity){
  const rules=[],singles=[],blocks=[],reject=[];
  for(let d=1;3*d<96;d++)for(let a=0;a+3*d<96;a++){
    let l=0,h=0,n=0,f=0,absent=false,right=false;
    for(let i=a;i<=a+3*d;i+=d){
      if(i<22)l|=1<<i;else if(i<45)h|=1<<(i-22);
      else if(i<51){if(!(centre&(1<<(i-45))))absent=true;}
      else if(i<73){n|=1<<(i-51);right=true;}
      else if(i<90){f|=1<<(i-73);right=true;}
      else {if(!(tail&(1<<(i-90))))absent=true;right=true;}
    }
    if(absent||!right)continue;
    const k=population(f);
    if(!n&&!f){reject.push([l,h]);continue;}
    if(!n&&k===1){blocks.push([l,h,f]);continue;}
    if(k===4)continue;
    if(!f&&!(n&(n-1)))singles.push([l,h,n]);
    rules.push([l,h,n,f,k]);
  }
  function baseFar(word){
    const l=word%(1<<22),h=Math.floor(word/(1<<22));let far=full17;
    for(const [a,b] of reject)if((l&a)===a&&(h&b)===b)return -1;
    for(const [a,b,f] of blocks)if((l&a)===a&&(h&b)===b)far&=~f;
    return far;
  }
  return {rules,singles,baseFar,capacity,farCapacity:knownFarCapacity||endCap(tail),full:full17};
}
function runMiddle(centre, optionalTails){
  const patterns=boundaryPatterns(),tails=optionalTails||[...new Set(patterns.map(k=>k[1]))];
  const capacity=makeContext().capacity, start=Math.ceil((43-population(centre))/2),groups=new Map(),results=[];
  for(let a=start;a<=24;a++){const words=[];halves51(centre,a,w=>words.push(w));groups.set(a,words);}
  for(const tail of tails){
    const useHeads=new Set(patterns.filter(r=>r[1]===tail).map(r=>r[0])),ctx=context96(centre,tail,capacity);
    const fixed=(BigInt(centre)<<45n)|(BigInt(tail)<<90n),base=43-population(centre)-population(tail);
    for(const [a,words] of groups){
      const stats=fastStats(),boards=[];let live=0,examined=0;
      function finish(w,near,available,need){
        live++;
        for(let far=available;;far=(far-1)&available){
          if(population(far)===need){
            examined++;const b=BigInt(w)|(BigInt(near)<<51n)|(BigInt(far)<<73n)|fixed;
            let good=true;for(let d=1n;3n*d<96n;d++)if(b&(b>>d)&(b>>(2n*d))&(b>>(3n*d))){good=false;break;}
            if(good)boards.push(String(b));
          }
          if(!far)break;
        }
      }
      for(const w of words)if(useHeads.has(w%64))speedWord(w,base-a,ctx,stats,undefined,finish);
      results.push({centre,tail,a,halfWords:words.length,eligible:stats.words,near:stats.nearNodes,residual:stats.active,live,examined,boards});
    }
  }
  return results;
}

function cross96(centre,a,b){
  const left=[],right=[];
  const lhist=halves51(centre,a,x=>left.push(x)),rhist=halves51(reverse6(centre),b,x=>right.push(x));
  const cut=1<<22,lo=x=>x%cut,hi=x=>Math.floor(x/cut),chunks=Math.ceil(right.length/32);
  if(!left.length||!right.length)return {centre,a,b,lhist,rhist,rawPairs:0,patternPairs:0,nodes:0,applied:0,boards:[]};
  const data=Array.from({length:45},()=>new Uint32Array(chunks));
  for(let j=0;j<right.length;j++)for(const [part,start] of [[lo(right[j]),0],[hi(right[j]),22]])
    for(let v=part;v;v&=v-1)data[start+31-Math.clz32(v&-v)][j>>>5]|=1<<(j&31);
  const planes=data.map(plane=>{let h='';for(let j=plane.length-1;j>=0;j--)h+=plane[j].toString(16).padStart(8,'0');return BigInt('0x'+h);});
  const full=(1n<<BigInt(right.length))-1n,groups=new Map();
  for(let d=1;3*d<96;d++)for(let s=0;s+3*d<96;s++){
    if(s>=45||s+3*d<=50)continue;
    let low=0,high=0,bad=full,absent=false;
    for(let i=s;i<=s+3*d;i+=d){
      if(i<22)low|=1<<i;else if(i<45)high|=1<<(i-22);
      else if(i<51){if(!(centre&(1<<(i-45))))absent=true;}else bad&=planes[95-i];
    }
    if(!absent){const k=low+cut*high;groups.set(k,(groups.get(k)||0n)|bad);}
  }
  const guards=[...groups].map(([key,bad])=>{const hex=bad.toString(16);let weight=0;
    for(const v of hex)weight+=Number('0112122312232334'[parseInt(v,16)]);
    return {l:lo(key),h:hi(key),bad,weight};
  }).sort((a,b)=>b.weight-a.weight);
  const boundary=new Map();let patternPairs=0;
  for(const [x,y] of boundaryPatterns()){
    const rev=reverse6(y);
    patternPairs+=(lhist.heads.find(p=>p[0]===x)?.[1]||0)*(rhist.heads.find(p=>p[0]===rev)?.[1]||0);
    let mask=full;for(let i=0;i<6;i++)mask&=rev&(1<<i)?planes[i]:~planes[i];
    boundary.set(x,(boundary.get(x)||0n)|mask);
  }
  let nodes=0,applied=0;const boards=[];left.sort((a,b)=>a-b);
  function trie(from,to){
    if(to-from===1){const x=left[from];return {l:lo(x),h:hi(x),x};}
    const start=left[from],end=left[to-1],u=lo(start)^lo(end),v=hi(start)^hi(end);
    const digit=v?22+31-Math.clz32(v):31-Math.clz32(u),marker=(Math.floor(start/2**digit)+1)*2**digit;
    let l=from,r=to;while(l<r){const m=(l+r)>>>1;if(left[m]<marker)l=m+1;else r=m;}
    const a=trie(from,l),b=trie(l,to);
    return {l:a.l&b.l,h:a.h&b.h,a,b};
  }
  function visit(t,low,high,live){
    nodes++;
    for(const g of guards)if((t.l&g.l)===g.l&&(t.h&g.h)===g.h&&((low&g.l)!==g.l||(high&g.h)!==g.h)){
      live&=~g.bad;applied++;if(!live)return;
    }
    if(t.a){visit(t.a,t.l,t.h,live);visit(t.b,t.l,t.h,live);return;}
    const hex=(live&(boundary.get(t.l&63)||0n)).toString(16);
    for(let i=hex.length,off=0;i>0;i-=8,off+=32){
      let bits=parseInt(hex.slice(Math.max(0,i-8),i),16)>>>0;
      while(bits){const k=off+31-Math.clz32(bits&-bits);bits=(bits&(bits-1))>>>0;
        let mask=BigInt(t.x)|(BigInt(centre)<<45n),w=BigInt(right[k]);
        for(let j=0;j<45;j++)if(w&(1n<<BigInt(j)))mask|=1n<<BigInt(95-j);
        for(let d=1n;3n*d<96n;d++)if(mask&(mask>>d)&(mask>>(2n*d))&(mask>>(3n*d)))throw Error('physical mismatch');
        boards.push(String(mask));
      }
    }
  }
  visit(trie(0,left.length),0,0,full);
  return {centre,a,b,lhist,rhist,rawPairs:left.length*right.length,patternPairs,nodes,applied,boards};
}

const fs=require('node:fs'),path=require('node:path');
const local=n=>JSON.parse(fs.readFileSync(path.join(__dirname,n),'utf8'));
function insertions(words,width,extra){
  let count=0;
  for(let origin=0;origin+width<=96;origin++){
    const outside=Array.from({length:96},(_,i)=>i).filter(i=>i<origin||i>=origin+width);
    for(const raw of words)for(let x=0;x<1<<outside.length;x++){
      if(population(x)!==extra)continue;
      let w=BigInt(raw)<<BigInt(origin);
      for(let k=0;k<outside.length;k++)if(x&(1<<k))w|=1n<<BigInt(outside[k]);
      let blocked=false;
      for(let d=1n;3n*d<96n;d++)if(w&(w>>d)&(w>>(2n*d))&(w>>(3n*d))){blocked=true;break;}
      if(!blocked)throw Error('free window extension '+w);count++;
    }
  }
  return count;
}
module.exports={runMiddle,boundaryPatterns,cross96,halves51,insertions,context96,endCap};
if(require.main===module){
  const arg=process.argv[2];
  if(arg==='join')console.log(JSON.stringify(cross96(59,19,19)));
  else if(arg==='windows')console.log(JSON.stringify({patterns:boundaryPatterns(),from90:insertions(local('catalogue40.json').boards,90,3),from93:insertions(local('six-ends93.json').all42,93,1)}));
  else if(arg!==undefined)console.log(JSON.stringify(runMiddle(Number(arg))));
  else throw Error('Specify a six-bit middle mask, windows, or join');
}
