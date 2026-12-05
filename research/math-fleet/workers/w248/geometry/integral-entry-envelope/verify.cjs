function frontiers(T) {
  let cur=[[1n,1n]],out=[];
  for(let d=0;d<=T;d++) {
    out.push(cur);
    const fresh=cur.flatMap(([x,y])=>[[y,x],[x+y,y]]);
    fresh.sort((a,b)=>a[0]!==b[0]?(a[0]>b[0]?-1:1):a[1]===b[1]?0:a[1]>b[1]?-1:1);
    let best=-1n;
    cur=fresh.filter(v=>{if(v[1]<=best)return false;best=v[1];return true;});
  }
  return out;
}
const fs=require('node:fs'),path=require('node:path');
const cert=JSON.parse(fs.readFileSync(path.join(__dirname,'four-phase-certificate.json'),'utf8'));
const raw=frontiers(33), base=cert.base.map(stage=>stage.map(p=>p.map(BigInt)));
function step([x,y],kind){return kind?[x+y,y]:[y,x];}
function equal(a,b){return a.every((x,i)=>x===b[i]);}
for(let t=0;t<8;t++) {
  const actual=raw[20+t];
  if(actual.length!==base[t].length||actual.some((p,i)=>!equal(p,base[t][i])))throw Error('base mismatch');
}
function entries(phase,time){
  const a=base[phase],b=base[phase+4];
  if(time===0)return a;
  if(time===1)return b;
  const x=entries(phase,time-1),y=entries(phase,time-2);
  return x.map((v,i)=>v.map((k,j)=>3n*k+y[i][j]));
}
for(const {s,dom,exact} of cert.transitions){
  for(let t=0;t<=1;t++){
    const a=entries(s,t),b=entries((s+1)%4,t+(s===3?1:0));
    if(dom.length!==2*a.length || exact.length!==b.length)throw Error('shape');
    a.forEach((v,i)=>[0,1].forEach(l=>{
      if(!step(v,l).every((x,k)=>x<=b[dom[2*i+l]][k]))throw Error('invalid dominance');
    }));
    b.forEach((v,i)=>{const j=exact[i];if(!equal(v,step(a[j>>1],j%2)))throw Error('unattained vertex');});
    for(let i=1;i<a.length;i++)if(a[i-1][0]<=a[i][0]||a[i-1][1]>=a[i][1])throw Error('unordered');
    if(a[0][0]<a[a.length-1][1])throw Error('maximum coordinate');
  }
}
const H=[1n,...raw.map(s=>s[0][0])];
for(let j=14;j<H.length;j++)if(H[j]!==3n*H[j-4]+H[j-8])throw Error('early maximum recurrence');
if(H[13]===3n*H[9]+H[5])throw Error('onset');
console.log('verified four symbolic phases, attaining paths and domination for all depths; H[0..15]='+H.slice(0,16).join(','));
