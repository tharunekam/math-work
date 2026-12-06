"use strict";

// Coordinates 0..15 are the main cube. In the direct 30-dimensional test the
// following four select the linear functional, four translate labels, and six guard.
function check(ok, why) { if (!ok) throw Error(why); }
function parity(x) { x^=x>>>16; x^=x>>>8; x^=x>>>4; return (0x6996>>>(x&15))&1; }
function bit(x,i) { return (x>>>i)&1; }
function pop(x) { let n=0; for (;x;x&=x-1)n++; return n; }
function guard(assignment,j,phase) {
  const next=(1+(j>>1))%3;
  return phase^parity((assignment>>>(2*next))&3)^(j&1);
}
function order(functional,shift) {
  const x=[],y=[];
  for(let tag=0;tag<16;tag++)(parity(tag&(functional||1))?y:x).push(tag^shift);
  return {x,y};
}
function mainStar(z,chart) {
  const {x,y}=chart;
  let total=0,linear=0,yp=0,result=0;
  const pair=[];
  for(let h=0;h<x.length;h+=2){
    const p=bit(z,x[h])^bit(z,x[h+1]); pair.push(p);total+=p;linear^=bit(z,x[h+1]);
  }
  for(const j of y)yp^=bit(z,j);
  for(let h=0;h<x.length;h++){
    const val=h<6?yp^pair[(1+(h>>1))%3]^(h&1):(total&1)^pair[h>>1]^(h&1);
    if(val) result|=1<<x[h];
  }
  const phi=linear^((total*(total-1)/2)&1);
  for(const j of y)if(phi^yp^bit(z,j))result|=1<<j;
  return result;
}
function canonical() {
  const chart=order(8,0),dim=16,num=2**dim,star=new Uint16Array(num),rows=Array(dim).fill(0),counts=Array.from({length:dim},()=>Array(dim).fill(0));
  for(let x=0;x<num;x++)star[x]=mainStar(x,chart);
  let squareCount=0,missing=0;
  for(let x=0;x<num;x++)for(let i=0;i<dim;i++)if(!bit(x,i)){
    const y=x^(1<<i),a=bit(star[x],i);check(a===bit(star[y],i),'undirected main edge');rows[i]+=a;
    if(!a){
      let directions=star[x]&star[y],locked=false;
      while(directions){const d=directions&-directions;directions^=d;if(bit(star[x^d],i)){locked=true;break;}}
      check(locked,'main omission has retained detour');missing++;
    }
    for(let j=i+1;j<dim;j++)if(!bit(x,j)){
      squareCount++;
      const e=a+bit(star[x],j)+bit(star[y],j)+bit(star[x^(1<<j)],i);
      check(e<4,'full main square');if(!e)counts[i][j]++;
    }
  }
  check(rows.every(x=>x===num/4),'exactly balanced rows');
  for(let i=0;i<dim;i++)for(let j=i+1;j<dim;j++)
    check(counts[i][j]===((i===6||i===7)&&j>=8?num/16:0),'conditional pair frequencies');
  return {squareCount,missing,rows,emptyPerMixedUnguardedPair:num/16};
}
function geometric() {
  const charts=Array.from({length:256},(_,s)=>order(s&15,s>>>4));
  const n=30,all=2**n-1,poolMask=(1<<16)-1,selectors=((1<<8)-1)<<16;
  function field(x) {
    const z=x&poolMask,chartsId=(x>>>16)&255,u=x>>>24;
    let out=mainStar(z,charts[chartsId]);
    const p=parity(x);out|=(p?(all^x):x)&selectors;
    for(let i=0;i<6;i++)if(guard(u,i,parity(z)))out|=1<<(24+i);
    return out;
  }
  let seed=24301,queries=0,faces=0,empty=0,guardDetours=0,omissions=0;
  for(let rep=0;rep<1536;rep++){
    seed=(Math.imul(seed,1664525)+1013904223)>>>0;
    const x=seed&all,at=field(x),near=Array.from({length:n},(_,i)=>field(x^(1<<i)));
    const chart=charts[(x>>>16)&255],X=new Set(chart.x),Y=new Set(chart.y);
    for(let i=0;i<n;i++){
      queries++;const present=bit(at,i);check(present===bit(near[i],i),'physical edge endpoint disagreement');
      if(!present){
        const locked=near.some((s,j)=>j!==i&&bit(at,j)&&bit(near[i],j)&&bit(s,i));
        check(locked,'physical absence requires a detour');omissions++;
        if(i>=16&&i<24){
          check(near.some((s,j)=>j>=24&&bit(at,j)&&bit(near[i],j)&&bit(s,i)),'missing selector needs common guard');guardDetours++;
        }
      }
      for(let j=i+1;j<n;j++){
        const k=present+bit(at,j)+bit(near[i],j)+bit(near[j],i);faces++;
        check(k<4,'geometric full square');
        if(k===0){check((X.has(i)&&Y.has(j))||(X.has(j)&&Y.has(i)),'empty square outside layer bipartition');empty++;}
      }
    }
  }
  return {sampledStars:1536,queries,faces,empty,omissions,guardDetours};
}
function fixedDirections(){
  // Exact average divided by the target frequency 1/8 before the six exceptions.
  let pairs=0,triangles=0,linkEigenvectors=0,cosets=0;
  for(let k=2;k<=5;k++){
    const m=2**k;
    for(let free=0;free<m;free++)for(let frozen=1;frozen<m;frozen++)if(!(free&frozen)){
      const parts=2**pop(free),sub=[];
      for(let a=free;;a=(a-1)&free){sub.push(frozen^a);if(!a)break;}
      const B=Array.from({length:m},()=>new Uint8Array(m));
      for(let i=0;i<m;i++)for(let j=0;j<m;j++){
        const s=sub.reduce((a,l)=>a+parity(l&(i^j)),0),b=2*s/sub.length;
        const explicit=1-(((i&free)===(j&free))?1-2*parity(frozen&(i^j)):0);
        check(b===explicit,'averaged affine cuts');B[i][j]=b;pairs++;
      }
      let tr=0;
      for(let i=0;i<m;i++){
        check(B[i].reduce((s,x)=>s+x,0)===m,'constant eigenfunction');
        for(let j=0;j<m;j++)for(let h=0;h<m;h++){tr+=B[i][j]*B[j][h]*B[h][i];triangles++;}
      }
      check(tr*parts*parts===m**3*(parts*parts-1),'third cycle moment');
      for(let b=free;;b=(b-1)&free){
        for(let i=0;i<m;i++){
          let sum=0;for(let j=0;j<m;j++)if((j&free)===b)sum+=B[i][j]*(1-2*parity(frozen&j));
          check(sum*parts===-m*((i&free)===b?1-2*parity(frozen&i):0),'localized negative eigenvalue');
        }
        linkEigenvectors++;if(!b)break;
      }
      cosets++;
    }
  }
  return {cosets,pairs,triangles,linkEigenvectors};
}
console.log(JSON.stringify({canonical:canonical(),geometric:geometric(),fixedDirections:fixedDirections()},null,2));
