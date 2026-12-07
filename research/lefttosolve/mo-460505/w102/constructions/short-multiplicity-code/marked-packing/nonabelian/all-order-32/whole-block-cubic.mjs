function wholeBlockCuts(T,rep) {
  const pop=x=>{x-=((x>>>1)&0x55555555);x=(x&0x33333333)+((x>>>2)&0x33333333);return (((x+(x>>>4))&0x0f0f0f0f)*0x01010101)>>>24};
  const mask=b=>b.reduce((m,x)=>m|1<<x,0),orbits=rep.generators.map(b=>[...new Set(T.map(row=>mask(b.map(x=>row[x]))))]), B=Int32Array.from(orbits.flat());
  if(B.length!==72||new Set(B).size!==72)throw Error('blocks');
  const pair=Array.from({length:32},()=>new Uint8Array(32));
  for(const b of B)for(let x=0;x<32;x++)if((b>>>x)&1)for(let y=x+1;y<32;y++)if((b>>>y)&1)pair[x][y]=1;
  let tri=0;for(let x=0;x<32;x++)for(let y=x+1;y<32;y++)for(let z=y+1;z<32;z++)if(!pair[x][y]&&!pair[x][z]&&!pair[y][z])tri++;
  const cnt=Array(19).fill(0),cap=Array(19).fill(0);let nodes=0,multiplicity=0;
  function dfs(Y,N) {
    nodes++;
    for(;;){
      const yy=Y,nn=N;
      for(let i=0;i<72;i++){
        const b=B[i],active=Y&b,absent=N&b,ny=pop(active);
        if(ny===3){if(absent)return;Y|=b}
        else if(ny===2&&pop(absent)===1)N|=b&~(Y|N);
      }
      if(pop(Y)>18||pop(N)>18)return;
      if(yy===Y&&nn===N)break;
    }
    const free=~(Y|N);
    if(free){const t=free&-free;dfs(Y|t,N);dfs(Y,N|t);return}
    const n=pop(Y);if(n<14)return;
    let nfull=0,dis=false;const F=[];
    for(let i=0;i<72;i++){const b=B[i];if((b&Y)===b){nfull++;if(!dis){for(const other of F)if(!(other&b)){dis=true;break}F.push(b)}}}
    if(nfull!==n-8)return;
    cnt[n]+=multiplicity;cap[n]+=multiplicity*(dis?1:3);
  }
  for(const orbit of orbits){multiplicity=orbit.length;dfs(orbit[0],0)}
  let maximum=0;
  for(let n=14;n<=18;n++){
    if(cnt[n]%(n-8)||cap[n]%(n-8))throw Error('bad double-count');
    cnt[n]/=n-8;cap[n]=Math.min(729,cap[n]/(n-8));maximum+=cap[n]*n*(n-8)*(n-13)/6;
  }
  return {uncovered_triangles:tri,nodes,high_cut_counts:cnt.slice(14),high_multiplicity_caps:cap.slice(14),required_cubic_lower:1728-27*tri,cubic_upper:maximum,excluded:maximum<1728-27*tri};
}
import {readFileSync} from 'node:fs';
const groups=JSON.parse(readFileSync(process.argv[2],'utf8')).groups;
const reps=JSON.parse(readFileSync(process.argv[3],'utf8'));
const out=reps.map(r=>({group:r.group,classes:r.classes.map(c=>wholeBlockCuts(groups[r.group],c))}));
console.log(JSON.stringify(out));
