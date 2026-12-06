"use strict";
// node radius_two_limit.js
// Reconstruct actual cube edges, scan all geometric squares, and compare all ball degrees.
function check(ok,why){if(!ok)throw Error(why);}
function cube(n){
  const N=1<<n,axes=Array.from({length:n},(_,i)=>i),sites=Array.from({length:N},(_,x)=>axes.filter(i=>(x>>i)&1));
  let count=0;const ix=Array.from({length:N},()=>Array(n)),slots=[];
  for(const i of axes)for(let x=0;x<N;x++)if(!(x&(1<<i))){ix[x][i]=ix[x|1<<i][i]=count++;slots.push([x,i]);}
  const faces=[];
  for(let x=0;x<N;x++)for(let i=0;i<n;i++)if(!(x>>i&1))for(let j=i+1;j<n;j++)if(!(x>>j&1))faces.push([ix[x][i],ix[x][j],ix[x|1<<i][j],ix[x|1<<j][i]]);
  return {n,axes,sites,slots,ix,faces};
}
const free=(g,e)=>g.faces.every(f=>!(e[f[0]]&&e[f[1]]&&e[f[2]]&&e[f[3]]));
const pc=x=>{let n=0;for(;x;x&=x-1)n++;return n;};
function radialIdentity(g,e,x){
 const n=g.n,edgeTotals=Array(n+1).fill(0),rowTotal=Array(n+1).fill(0);
 for(let S=0;S<(1<<n);S++){
   const r=pc(S); for(let t=S;;t=(t-1)&S){const v=x^t;for(let i=0;i<n;i++){
    const z=e[g.ix[v][i]];rowTotal[r]+=z;
    if((S>>i&1)&&!(t>>i&1))edgeTotals[r]+=z;
   } if(!t)break;}
 }
 for(let r=0;r<=n;r++)check(rowTotal[r]===2*edgeTotals[r]+(edgeTotals[r+1]||0),"rooted face identity");
 return n+1;
}
function cloneBalanced(g,e,h){
 const group=h.axes.map(i=>i%g.n), labels=g.axes.map(k=>h.axes.filter(i=>group[i]===k));
 const repr=h.sites.map(s=>s.reduce((a,i)=>a^(1<<group[i]),0));
 const masks=labels.map(xs=>xs.reduce((s,j)=>s|(1<<j),0));
 function present(x,i){
   const t=group[i], block=labels[t], face=x&masks[t], sm=pc(face);
   if(sm===0)return true;
   if(sm!==1)return false;
   const prev=31-Math.clz32(face),p=block.indexOf(prev),q=block.indexOf(i),m=block.length;
   const odd=m%2?m:m+1; // On even blocks delete the last vertex of an odd cyclic tournament.
   return (q-p+odd)%odd<=(odd-1)/2;
 }
 return Uint8Array.from(h.slots,([x,i])=>present(x,i)&&e[g.ix[repr[x]][group[i]]]);
}
function closed(g,e,r){let d=g.n;for(let x=0;x<g.sites.length;x++)if(g.sites[x].length<=r)d=Math.min(d,g.ix[x].reduce((s,id)=>s+e[id],0));return d;}
const q4=cube(4),seed=Uint8Array.from(q4.slots,(_,id)=>Number((0xe7dbe77en>>BigInt(id))&1n));
check(q4.ix.every(ids=>ids.reduce((s,id)=>s+seed[id],0)===3),"Q4 regularity");
check(q4.faces.every(f=>f.reduce((s,id)=>s+seed[id],0)%2===1),"Q4 odd faces");
const t16=(x,i)=>{const parity=[0,4,8,12].reduce((p,z)=>p|((pc((x>>z)&15)&1)<<(z/4)),0);
 const a=i>>2,b=i&3;
 return seed[q4.ix[parity][a]]===seed[q4.ix[(x>>(a*4))&15][b]]?1:0;
};
const vals=new Uint8Array((1<<16)*16);for(let x=0;x<(1<<16);x++){let d=0;for(let i=0;i<16;i++)d+=vals[16*x+i]=t16(x,i);check(d===10,"Q16 regularity");}
let f16=0;for(let x=0;x<(1<<16);x++)for(let i=0;i<16;i++)if(!(x>>i&1))for(let j=i+1;j<16;j++)if(!(x>>j&1)){
 const z=vals[16*x+i]+vals[16*x+j]+vals[16*(x^(1<<i))+j]+vals[16*(x^(1<<j))+i];check(z===1||z===3,"Q16 odd face");++f16;}
const report={powerFourSeed:{q4Degree:3,q4Squares:q4.faces.length,q16Degree:10,q16Squares:f16},cases:[]};
for(let n=1;n<=4;n++){
 const g=cube(n),h=cube(2*n);let cnt=0,num=0,squares=0,profiles=0;
 const masks=n<=3?Array.from({length:2**g.slots.length},(_,x)=>BigInt(x)):[0n,0xe7dbe77en,0x6bd69bcdn,0x15031044n,0x300c3068n,0x6f9f54fcn];
 for(const mask of masks){const e=Uint8Array.from(g.slots,(_,id)=>Number(mask>>BigInt(id)&1n));if(!free(g,e))continue;++cnt;
  for(let x=0;x<g.sites.length;x++)num+=radialIdentity(g,e,x);
  const u=cloneBalanced(g,e,h);check(free(h,u),"balanced clone must be square-free");squares+=h.faces.length;
  for(let r=0;r<=n;r++){check(2*closed(h,u,r)>=Math.floor(h.n/g.n)*(2*closed(g,e,r)-r),"radius preservation");profiles++;}
 }
 report.cases.push({n,graphs:cnt,finiteRootedLayerIdentities:num,balancedCloneSquares:squares,radiusChecks:profiles});
}
for(let r=1;r<=10000;r++){let t=1;while(2*t<3*r)t*=2;check(t<3*r&&9*r*(t-r)>=2*t*t,"dyadic inequality");}
report.dyadicIntegerChecks=10000;
report.innerTournamentSizesChecked=0;
for(let m=1;m<=250;m++){
 const odd=m%2?m:m+1, arc=(i,j)=>i!==j&&(j-i+odd)%odd<=(odd-1)/2;
 for(let i=0;i<m;i++){let d=1;for(let j=0;j<m;j++)if(i!==j){check(arc(i,j)!==arc(j,i),"tournament");d+=+arc(i,j);}
 check(2*d>=m,"singleton lower bound");}report.innerTournamentSizesChecked++;
}
process.stdout.write(JSON.stringify(report,null,2)+"\n");
