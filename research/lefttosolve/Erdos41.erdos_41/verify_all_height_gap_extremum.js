'use strict';
const {decideOldGaps}=require('./decide_prescribed_old_gaps.js');
/*
  Complete replay for the maximum initial positive-gap count of ordinary B3
  rows, allowing unbounded integer witnesses and arbitrary moduli.
  Usage: node verify_all_height_gap_extremum.js
  The proofs of every pruning rule appear in AllHeightOldGapExtremum.md.
*/
function localSize(maxH){
  const sigma=new Uint8Array(3*maxH+1), seen=new Uint32Array(3*maxH+1);
  const raw=Array.from({length:maxH+1},()=>new Uint8Array(maxH+1)),levels=[];
  let nonce=0;sigma[0]=1;
  function visit(A,pairs,gap){
    const n=A.length,last=A[n-1];levels[n]=(levels[n]||0)+1;
    if(n>1)raw[last][gap]=Math.max(raw[last][gap],n);
    for(let x=last+1;x<=maxH;++x){
      ++nonce;let valid=true;const newS=[];
      function add(s){if(sigma[s]||seen[s]===nonce)return false;seen[s]=nonce;newS.push(s);return true;}
      for(const p of pairs)if(!add(x+p)){valid=false;break;}
      if(!valid)continue;
      for(const a of A)if(!add(2*x+a)){valid=false;break;}
      if(!valid||!add(3*x))continue;
      const ps=A.map(a=>x+a);ps.push(2*x);
      for(const s of newS)sigma[s]=1;
      visit([...A,x],[...pairs,...ps],Math.min(gap,x-last));
      for(const s of newS)sigma[s]=0;
    }
  }
  visit([0],[0],maxH+1);
  for(let h=1;h<=maxH;++h)for(let g=h;g>=1;--g)raw[h][g]=Math.max(raw[h][g],raw[h-1][g],g<h?raw[h][g+1]:0);
  return {table:raw.map(x=>Array.from(x)),levels};
}

function caps(H,g,local){const L=Math.ceil(H/2)+1;let T=0;for(let t=2;t<=Math.min(Math.floor(4*H/L)+1,Math.floor(H/g)+1,local);++t)
 if(t*L<=2*H-g+1+t*(t-1)+t*(t-1)*(t-2)/3)T=t;
 let R=0;for(let r=0;r<=Math.min(2*(T-2),Math.floor(2*(3*H-g)/L)-1);++r){let t=r+2;
 if(t*L<=3*H-2*g+1+t*(T-1)+t*(t-1)/2*(T-2))R=r;}
 return {T,R};}
'use strict';
function possibleViolator(g,Hlimit,R,T,full=true,ambient=0){
  // Run after deriving R,T for the assumed ambient horizon using padding.
  const needed=ambient?Math.ceil(ambient/2)+1:0;
  const zMax=ambient?R-(2*needed-ambient-1):R-1;
  const f=new Uint8Array(Hlimit+1);f[g]=1;
  const G=[g], stats={g,max:g,nodes:0,reach:[],holes:0,double:0,oldSlots:0,boot:0,structural:0,forced:0};
  const old=new Uint16Array(Hlimit+1),sum=new Uint16Array(Hlimit+1);
  const oracle={nodes:0};
  function step(x,z,dbl,even){
    ++stats.nodes;stats.max=Math.max(stats.max,x-1);
    if(ambient && G.length+ambient-x+1<needed)return;
    if(x>Hlimit){if(!ambient||decideOldGaps(G,ambient,oracle))stats.reach.push(G.slice());return;}
    if(!even && x-1>2*(2*Math.ceil((g+R-1)/2)+2*(T-2)+1)){
      ++stats.boot;return;
    }
    for(let bit=0;bit<=1;bit++){
      const u=f[x-g]+bit;
      const nz=z+Number(u===0),nd=dbl+Number(u===2);
      if(nz>zMax){++stats.holes;continue;}
      if(nd>R){++stats.double;continue;}
      if(!bit){step(x+1,nz,nd,even);continue;}
      if((x%2===0 && f[x/2]) || old[x]>R || sum[x]>2*(T-2)){++stats.oldSlots;continue;}
      let bad=false;f[x]=1;
      for(const y of G){
        old[x-y]++;if(f[x-y] && old[x-y]>R)bad=true;
        if(x+y<=Hlimit)sum[x+y]+=2;
      }
      if(2*x<=Hlimit)sum[2*x]++;
      G.push(x);
      if(bad)++stats.oldSlots;
      else if(full && sum[x]>0 && !decideOldGaps(G,x,oracle))++stats.structural;
      else step(x+1,nz,nd,even||x%2===0);
      G.pop();
      if(2*x<=Hlimit)sum[2*x]--;
      for(const y of G){old[x-y]--;if(x+y<=Hlimit)sum[x+y]-=2;}
      f[x]=0;
    }
  }
  if(2*g<=Hlimit)sum[2*g]=1;
  step(g+1,0,0,g%2===0);
  return {...stats,oracle:oracle.nodes};
}

function run(){
  const table=localSize(83),finite=[];
  for(let h=1;h<=83;++h){
    let nodes=0,oracleNodes=0;const exceptions=[];
    for(let g=1;4*g<=h;++g){
      const {R,T}=caps(h,g,table.table[h][g]);
      if(R<2*(Math.ceil(h/2)+1)-h-1)continue;
      const r=possibleViolator(g,h,R,T,true,h);
      nodes+=r.nodes;oracleNodes+=r.oracle;exceptions.push(...r.reach);
    }
    finite.push({h,nodes,oracleNodes,exceptions});
  }
  const tail=[];
  for(let g=1;g<=18;++g){
    const r=possibleViolator(g,60,4,4,false);
    if(r.reach.length)throw Error('unclosed large-height branch');
    tail.push([g,r.max,r.nodes]);
  }
  const exceptional=finite.filter(r=>r.exceptions.length).map(r=>[r.h,r.exceptions]);
  const expected=[[4,[[1,3,4]]],[8,[[2,5,6,7,8]]]];
  if(JSON.stringify(exceptional)!==JSON.stringify(expected))throw Error('unexpected exceptional pattern');
  return {finiteHeights:finite.length,exceptional,
    localNormalizedRowCounts:table.levels,
    finiteBinaryNodes:finite.reduce((n,r)=>n+r.nodes,0),
    finiteIdentificationNodes:finite.reduce((n,r)=>n+r.oracleNodes,0),
    tailDepth:tail.map(a=>a[1]),tailNodes:tail.reduce((n,a)=>n+a[2],0)};
}
if(typeof module!=='undefined' && require.main===module)console.log(JSON.stringify(run()));
