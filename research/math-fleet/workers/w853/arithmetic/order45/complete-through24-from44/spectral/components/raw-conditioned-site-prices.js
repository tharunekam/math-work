'use strict';
function priceGrid(n,L,lo,hi,c,graph,bins,sites) {
  const N=BigInt(n),U=1000000n,C=10n**12n,R=10n**10n;
  const floor=(a,b)=>a/b-(a%b<0n?1n:0n),ceil=(a,b)=>-floor(-a,b),abs=a=>a<0n?-a:a;
  const A=c.map((x,i)=>c.map((y,j)=>Number(x)/1e12*(Number(y)/1e12)*Math.abs(i-j)/(n*n)));
  const spec=[[2,'absolute','a2'],[3,'signed','s3'],[3,'absolute','a3'],[4,'absolute','a4'],[5,'absolute','a5'],[6,'absolute','a6'],[7,'absolute','a7'],[8,'absolute','a8'],[2,'lower','low2']];
  const den=N*C**3n*U*U,lowSite=Array.from({length:n},(_,i)=>BigInt(Math.max(lo*1000,sites[Math.min(i,n-1-i)][0]))),highSite=Array.from({length:n},(_,i)=>BigInt(Math.min(hi*1000,sites[Math.min(i,n-1-i)][1])));if(lowSite.some((v,i)=>v>highSite[i]))throw Error('empty coordinate intersection');
  const out=bins.map(([left,right])=>({values:{lo,hi,left,right},rows:{}})),edgeStats=[];
 const taus=[-800,-400,-200,-100,-64,-40,-25,-16,-10,-6,-4,-2,-1,0];const sums=Array.from({length:n},(_,d)=>{let a=0n;for(let i=0;i+d<n;i++)a+=c[i]*c[i+d];return a;});
 const rawCost=(d,j,t)=>{const delta=BigInt(j-d),adjust=delta<0n?100000000002n:99999999998n;return ceil(BigInt(t)*2n*sums[d]*delta*adjust*R,1000n*BigInt(L)*C*C*100000000000n);};
  for(const [p,kind,key]of spec) {
    const signed=kind==='signed',negative=kind==='lower',P=BigInt(p);
    const rhs=A.map(r=>r.reduce((t,v)=>{const z=n*v-1;return t-v*(signed?-p*z**(p-1):Math.sign(z)*p*Math.abs(z)**(p-1));},0));
    const H=A.map((r,i)=>[...r.map((v,j)=>v+(i===j?1:0)),rhs[i]]);
    for(let k=0;k<n;k++){let j=k;for(let i=k+1;i<n;i++)if(Math.abs(H[i][k])>Math.abs(H[j][k]))j=i;[H[j],H[k]]=[H[k],H[j]];const d=H[k][k];for(let a=k;a<=n;a++)H[k][a]/=d;for(let i=0;i<n;i++)if(i!==k){const g=H[i][k];for(let a=k;a<=n;a++)H[i][a]-=g*H[k][a];}}
    const h=H.map(row=>BigInt(Math.round(row[n]*1e6))),hs=rhs.map(x=>BigInt(Math.round(x*1e6))),unit=U**P;
    function point(t,d){return (signed?(U-t)**P:abs(U-t)**P)+d*(t-U)*U**(P-2n);}
    function upper(a,b,d){const u=point(a,d),v=point(b,d);if(negative){let x=U-floor(d,2n);if(x<a)x=a;if(x>b)x=b;return -(point(x,d)-1n);}
      let mx=u>v?u:v;if(signed&&d>=0n){let y=BigInt(Math.floor(Math.sqrt(Number(d*U)/3)));while(3n*y*y>d*U)y--;while(3n*(y+1n)**2n<=d*U)y++;const x=U+y;if(x>=a&&x<b){const z=point(x,d)+d*U-3n*y*y;if(z>mx)mx=z;}}return mx;}
    const rays=Array.from({length:26},()=>Array.from({length:n},()=>Array(n).fill(0)));
    const width=Math.floor(Math.sqrt(L));for(let d=1;d<n;d++)for(let j=Math.max(1,d-width);j<=Math.min(n-1,d+width);j++){
      const g=Array(26).fill(0n);for(let i=0;i+d<n;i++){const r=i+d,z=c[i]*c[r]*BigInt(j),a=floor(z*lowSite[i]*lowSite[r]*(C-20n)*U,den),b=ceil(z*highSite[i]*highSite[r]*(C+20n)*U,den);
       g[0]+=2n*upper(a,b,h[i]+h[r]);if(i<25)g[i+1]+=upper(a,b,hs[i]);if(r<25)g[r+1]+=upper(a,b,hs[r]);}
      for(let k=0;k<26;k++)rays[k][d][j]=Number(ceil(g[k]*R,(k===0?N*N:N)*unit));}
    const base=1000n*U*BigInt(L), pu=1000n*U;let candidates=Array.from({length:26},()=>[]);
    for(let off=0;off<taus.length;off+=5){const ts=taus.slice(off,off+5);const fs=[];for(let k=0;k<26;k++)for(const t of ts){fs.push((d,j)=>rays[k][d][j]+Number(rawCost(d,j,t)));}
    const ext=graph.maximize(n,L,fs);edgeStats.push(ext.stats);for(let k=0;k<26;k++)for(let j=0;j<ts.length;j++)candidates[k].push(ext.best[k*ts.length+j]);}
    const sign=negative?-1n:1n;
    for(const cell of out){const [l,hb]=[cell.values.left,cell.values.right],vals=candidates.map((vv,k)=>{
      const diagonal=k?point(0n,hs[k-1]):h.reduce((z,v)=>z+point(0n,2n*v),0n);let best=null;
      for(let i=0;i<taus.length;i++){const t=taus[i],u=vv[i]-floor(BigInt(t)*BigInt(t>=0?l:hb)*R,pu);if(best===null||u<best)best=u;}
      const withDiag=best+ceil(sign*diagonal*R,(k?N:N*N)*unit);return Number(sign*ceil(withDiag*U,R));
    });cell.values[key]=vals[0];cell.rows[key]=vals.slice(1);}
  }
  for(const {values,rows}of out){
  values.row=Array.from({length:7},(_,j)=>Math.max(...rows['a'+(j+2)]));values.bounds=rows.a2.map((v,i)=>[rows.low2[i],v]);
  const all=[...values.bounds,...values.bounds.slice(0,-1).reverse()],D=N*U;
  values.avg2=Number(ceil(all.reduce((z,p)=>z+BigInt(p[1])**2n,0n),D));let opt=null;
  for(let mid=250000;mid<=350000;mid+=1000){const variance=all.reduce((s,[a,b])=>s+BigInt(Math.max(Math.abs(a-mid),Math.abs(b-mid)))**2n,0n);if(opt===null||variance<opt){opt=variance;values.center=mid;}}
  values.variance2=Number(ceil(opt,D));delete values.low2;
  }return {values:out.map(x=>x.values),edge:edgeStats[0]};
}
module.exports={priceGrid};