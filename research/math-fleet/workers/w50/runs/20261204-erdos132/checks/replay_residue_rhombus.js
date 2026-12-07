const replay = function replay(){
  const res={configurations:0,cycles:0,gramChecks:0,equalCycles:0,midpointChecks:0,lightCycles:0,certificates:0,midpointOnlyCertificates:0,extraOverLightCount:0,failures:0};
  const pts=Array.from({length:16},(_,i)=>[i%4,Math.floor(i/4)]);
  const mods=[3,4,5,7,8,11], residues=[2,3,5,7];
  const mod=(x,m)=>((x%m)+m)%m;
  function check(ids){
    const n=ids.length;res.configurations++;
    const D=ids.map(i=>ids.map(j=>(pts[i][0]-pts[j][0])**2+(pts[i][1]-pts[j][1])**2));
    const freq=new Map();
    for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)freq.set(D[i][j],(freq.get(D[i][j])||0)+1);
    const rare=[...freq.values()].filter(x=>x<=n).length;
    const coarse=mods.map(m=>{const c=Array(m).fill(0);for(const [x,f] of freq)c[mod(x,m)]+=f;return c;});
    let certificate=false, midOnly=false, extra=false;
    for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let k=j+1;k<n;k++)for(let l=k+1;l<n;l++)
    for(const [a,b,c,d] of [[i,j,k,l],[i,j,l,k],[i,k,j,l]]){
      res.cycles++;
      const t=D[a][b],s=D[b][c],r=D[c][d],w=D[a][d],u=D[a][c],v=D[b][d];
      const A=2*t,B=t+u-s,C=t+w-v,E=2*u,F=u+w-r,G=2*w;
      if(A*E*G+2*B*C*F-A*F*F-E*C*C-G*B*B!==0)throw Error("Gram");
      res.gramChecks++;
      const eq=t===s&&t===r&&t===w;
      const diff=u+v-4*t;
      const witnesses=D.map((_,e)=>2*(D[a][e]+D[c][e]-D[b][e]-D[d][e])-u+v);
      if(eq){res.equalCycles++;if(diff!==0)throw Error("diagonal");
        for(const z of witnesses){res.midpointChecks++;if(z!==0)throw Error("midpoint");}}
      for(let mi=0;mi<mods.length;mi++){
        const m=mods[mi],q=mod(t,m),counts=coarse[mi];
        if(counts[q]>n||mod(s,m)!==q||mod(r,m)!==q||mod(w,m)!==q)continue;
        res.lightCycles++;
        const diag=residues.some(p=>mod(diff,p)!==0);
        const mid=residues.some(p=>witnesses.some(z=>mod(z,p)!==0));
        if(diag||mid){
          if(rare<2)throw Error("rarity");
          certificate=true;
          if(!diag&&mid)midOnly=true;
          if(counts.filter(f=>f>0&&f<=n).length<2)extra=true;
        }
      }
    }
    if(certificate)res.certificates++;
    if(midOnly)res.midpointOnlyCertificates++;
    if(extra)res.extraOverLightCount++;
  }
  function subsets(start,ids,n){if(ids.length===n){check(ids);return;}for(let i=start;i<=16-(n-ids.length);i++)subsets(i+1,ids.concat(i),n);}
  subsets(0,[],5);subsets(0,[],6);
  return res;
};
console.log(JSON.stringify(replay()));
