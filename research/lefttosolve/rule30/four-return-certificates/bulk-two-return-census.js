'use strict';
// Each retained length-d word has a white final A at its eastern edge.
function components(d){
  if(!Number.isInteger(d)||d<2||d>25)throw Error('supported widths 2..25');
  const N=2**(d-1),M=N-1,valid=new Uint8Array(2*N),degI=new Uint8Array(N),degO=new Uint8Array(N);
  let allowed=0;
  for(let w=0;w<2*N;w++){
    let A=0,B=w;
    for(let t=0;t<d;t++){A^=(A|B)<<1;B^=A|(B<<1);}
    if(((A>>>d)&1)===0){valid[w]=1;degO[w&M]++;degI[w>>>1]++;allowed++;}
  }
  const queue=new Int32Array(N);
  let head=0,tail=0;
  function drop(v){if(degO[v]<128&&(!degI[v]||!degO[v])){degO[v]|=128;queue[tail++]=v;}}
  for(let v=0;v<N;v++)drop(v);
  while(head<tail){
    const u=queue[head++];
    for(let b=0;b<2;b++){
      const w=u+b*N,v=w>>>1;
      if(valid[w]&&degO[v]<128){degI[v]--;drop(v);}
      const w0=2*u+b,p=w0&M;
      if(valid[w0]&&degO[p]<128){degO[p]--;drop(p);}
    }
  }
  const nodes=[];
  for(let i=0;i<N;i++)if(degO[i]<128)nodes.push(i);
  const map=new Map(nodes.map((n,i)=>[n,i])),g=nodes.map(()=>[]),back=nodes.map(()=>[]);
  for(let i=0;i<nodes.length;i++){const v=nodes[i];for(let b=0;b<2;b++){
    const w=v+N*b,j=map.get(w>>>1);if(valid[w]&&j!==undefined){g[i].push(j);back[j].push(i);}
  }}
  const seen=new Uint8Array(g.length),order=[];
  for(let i=0;i<g.length;i++)if(!seen[i]){
    const st=[[i,0]];seen[i]=1;
    while(st.length){const top=st.at(-1),v=top[0];if(top[1]===g[v].length){order.push(v);st.pop();continue;}
      const z=g[v][top[1]++];if(!seen[z]){seen[z]=1;st.push([z,0]);}}
  }
  const lab=new Int32Array(g.length).fill(-1),sizes=[],edges=[];
  for(let k=order.length-1;k>=0;k--){const i=order[k];if(lab[i]!==-1)continue;
    const index=sizes.length,st=[i];sizes[index]=0;edges[index]=0;lab[i]=index;
    while(st.length){const v=st.pop();sizes[index]++;for(const w of back[v])if(lab[w]===-1){lab[w]=index;st.push(w);}}
  }
  for(let i=0;i<g.length;i++)for(const v of g[i])if(lab[v]===lab[i])edges[lab[i]]++;
  const split=sizes.map((n,i)=>edges[i]>n?i:-1).filter(i=>i>=0);
  const bounds=[];
  for(const group of split){
    const V=Array.from({length:g.length},(_,i)=>i).filter(i=>lab[i]===group),idx=new Map(V.map((x,i)=>[x,i]));
    const data=V.map(v=>g[v].filter(w=>idx.has(w)).map(w=>idx.get(w)));
    let u=new Array(V.length).fill(1n);
    const n=512;
    for(let t=0;t<n;t++)u=data.map(ls=>ls.reduce((v,i)=>v+u[i],0n));
    const max=u.reduce((x,y)=>x>y?x:y,0n),ceil=(max-1n).toString(2).length;
    bounds.push({vertices:V.length,path_length:n,max_path_count:max.toString(),ceiling_log2:ceil});
  }
  const recurrent=sizes.map((v,i)=>[v,edges[i]]).filter(([v,e])=>e>=v).sort((a,b)=>b[0]-a[0]||b[1]-a[1]);
  return {lag:d,words:2*N,accepted_words:allowed,trimmed_vertices:g.length,
    trimmed_edges:g.reduce((s,v)=>s+v.length,0),recurrent_components:recurrent,branched:recurrent.filter(([v,e])=>v<e).length, bounds};
}
if(typeof module!=='undefined'&&require.main===module)console.log(JSON.stringify(process.argv.slice(2).map(x=>components(Number(x))),null,2));
