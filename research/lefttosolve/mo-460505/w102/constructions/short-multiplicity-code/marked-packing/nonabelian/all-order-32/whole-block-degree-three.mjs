function scalarSeparators(caps,tri){
  const binom=n=>[1,n,n*(n-1)/2,n*(n-1)*(n-2)/6],rhs=[729,32*243,496*81,4960*27];
  const vars=[...Array.from({length:11},(_,i)=>binom(8+i)),[0,0,0,1],...[0,1,2,3].map(i=>[0,1,2,3].map(j=>+(i===j)))];
  const det=([a,b,c],[d,e,f],[g,h,i])=>a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g);
  const gcd=(a,b)=>b?gcd(b,a%b):a;
  let best;
  for(let i=0;i<vars.length;i++)for(let j=i+1;j<vars.length;j++)for(let k=j+1;k<vars.length;k++) {
    const w=[0,1,2,3].map(h=>(h%2?-1:1)*det(...[i,j,k].map(z=>vars[z].filter((_,q)=>q!==h))));
    const norm=w.reduce((g,x)=>gcd(g,Math.abs(x)),0);if(!norm)continue;
    for(const s of [-1,1]){
      const z=w.map(x=>s*x/norm);
      const dot=(a,b)=>a.reduce((u,x,i)=>u+x*b[i],0);
      const needed=dot(z,rhs)-27*tri*Math.max(z[3],0);
      const possible=caps.reduce((a,cap,n)=>a+cap*Math.max(0,dot(z,binom(n))),0);
      if(needed>possible&&(!best||z.reduce((a,b)=>a+Math.abs(b),0)<best.coefficients.reduce((a,b)=>a+Math.abs(b),0)))best={coefficients:z,needed,possible};
    }
  }
  return best||null;
}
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
      if(pop(Y)>18||pop(N)>22)return;
      if(yy===Y&&nn===N)break;
    }
    const free=~(Y|N);
    if(free){const t=free&-free;dfs(Y|t,N);dfs(Y,N|t);return}
    const n=pop(Y);if(n<10)return;
    let nfull=0,dis=false;const F=[];
    for(let i=0;i<72;i++){const b=B[i];if((b&Y)===b){nfull++;if(!dis){for(const other of F)if(!(other&b)){dis=true;break}F.push(b)}}}
    if(nfull!==n-8)return;
    cnt[n]+=multiplicity;cap[n]+=multiplicity*(dis?1:3);
  }
  for(const orbit of orbits){multiplicity=orbit.length;dfs(orbit[0],0)}
  let maximum=0;
  for(let n=10;n<=18;n++){
    if(cnt[n]%(n-8)||cap[n]%(n-8))throw Error('bad double-count');
    cnt[n]/=n-8;cap[n]=Math.min(729,cap[n]/(n-8));maximum+=cap[n]*Math.max(0,n*(n-8)*(n-13)/6);
  }
  cap[8]=cap[9]=729;
  const candidates=scalarSeparators(cap,tri);
  return {uncovered_triangles:tri,nodes,known_cut_counts_from_10:cnt.slice(10),multiplicity_caps_from_8:cap.slice(8),certificate:candidates};
}
import {readFileSync} from 'node:fs';
const G=JSON.parse(readFileSync(process.argv[2],'utf8')).groups;
const R=JSON.parse(readFileSync(process.argv[3],'utf8')),first=JSON.parse(readFileSync(process.argv[4],'utf8'));
const out=R.map((q,k)=>({group:q.group,classes:q.classes.map((c,i)=>first[k].classes[i].excluded?null:wholeBlockCuts(G[q.group],c))}));
console.log(JSON.stringify(out));
