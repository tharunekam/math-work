/** Replay a factoradic matching using physical four-term progressions and enumerate every extension. */
export function replayMatchings(families, shuffle=false) {
  const all=[],reports=[];
  const spread=(word,parity)=>{let a=0;for(let j=0;j<23;j++)if(word&(1<<j))a+=2**(2*j+parity);return a;};
  for(const f of families) {
    const {p,m,k,target}=f,L=Math.ceil(m/2),R=Math.floor(m/2),bitmask=2**L-1;
    const primitives=[],mono=Array.from({length:m},()=>[]);
    for(let d=1;3*d<m;d++)for(let a=0;a+3*d<m;a++){
      const r=[a,a+d,a+2*d,a+3*d],b=r.reduce((w,i)=>w|1<<i,0);
      for(const i of r)mono[i].push(b^(1<<i));
    }
    for(let d=1;3*d<45;d+=2)for(let a=0;a+3*d<45;a++){
      const r=[a,a+d,a+2*d,a+3*d],fix=r.filter(i=>(i%2)===p),moving=r.filter(i=>(i%2)!==p).map(i=>i>>1);
      primitives.push([32*a+d,(1<<(fix[0]>>1))|(1<<(fix[1]>>1)),moving[0],moving[1]]);
    }
    const report={parity:p,weight:k,profiles:f.rows.length,nodes:0,largest:0,accepted:0,matched_edges:0};
    for(const [word,code] of f.rows){
      const lookup=Array.from({length:m},()=>new Int16Array(m).fill(-1)),neighbors=new Int32Array(m);
      for(const [n,b,i,j] of primitives)if((b&word)===b){
        neighbors[i]|=1<<j;neighbors[j]|=1<<i;
        if(lookup[i][j]<0){lookup[i][j]=n;lookup[j][i]=n;}
      }
      const available=Array.from({length:R},(_,v)=>v);
      const us=code%2**L,groups=[];let z=Math.floor(code/2**L);
      for(let i=0;i<L;i++){
        const a=2*i;
        if(!(us&(1<<i))){groups.push([a]);continue;}
        const n=available.length,j=z%n;z=Math.floor(z/n);const b=2*available.splice(j,1)[0]+1;
        if(lookup[a][b]<0)throw Error('matched pair lacks a physical progression');
        groups.push([a,b]);report.matched_edges++;
      }
      for(const j of available)groups.push([2*j+1]);
      const flat=groups.flat().sort((a,b)=>a-b);
      if(z||flat.length!==m||flat.some((j,i)=>j!==i))throw Error('matching partition invalid');
      const degree=i=>{let n=0;for(let v=neighbors[i];v;v&=v-1)n++;return n;};
      if(shuffle)groups.sort((a,b)=>b.reduce((s,j)=>s+degree(j),0)/b.length-a.reduce((s,j)=>s+degree(j),0)/a.length);
      let visits=0;
      function go(i,t,mask){
        visits++;
        if(!t){all.push(spread(word,p)+spread(mask,1-p));report.accepted++;return;}
        if(groups.length-i<t)return;
        if(groups.length-i>t)go(i+1,t,mask);
        for(const j of groups[i]){
          if((mask&neighbors[j])||mono[j].some(b=>(mask&b)===b))continue;
          go(i+1,t-1,mask|(1<<j));
        }
      }
      go(0,target,0);report.nodes+=visits;report.largest=Math.max(report.largest,visits);
    }
    reports.push(report);
  }
  all.sort((a,b)=>a-b);if(new Set(all).size!==all.length)throw Error('duplicate physical board');
  return {all,reports};
}
