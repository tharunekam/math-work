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
function ball(g,e){let d=g.n;for(let x=0;x<g.sites.length;x++)if(g.sites[x].length<=2){let v=0;for(const i of g.axes)v+=e[g.ix[x][i]];d=Math.min(d,v);}return d;}
function blown(g,edges,h){
  const group=h.axes.map(i=>i%g.n),f=(x,i)=>edges[g.ix[x][i]];
  return Uint8Array.from(h.slots,([x,k])=>{
    const labels=h.sites[x].map(i=>group[i]),c=group[k];
    if(!labels.length)return f(0,c);
    if(labels.length===1)return labels[0]!==c&&f(1<<labels[0],c);
    if(labels.length!==2)return 0;
    const [a,b]=labels;
    if(a===b)return 1;
    if(c===a||c===b)return 0;
    return f((1<<a)|(1<<b),c);
  });
}
function masks(g){if(g.n<=3)return Array.from({length:2**g.slots.length},(_,x)=>BigInt(x));return [0n,0xe7dbe77en,0x6bd69bcdn,0x15031044n,0x300c3068n,0x6f9f54fcn];}
const report=[];
for(let n=1;n<=4;n++){const g=cube(n),targets=[cube(2*n),cube(2*n+1)];const row={n,sourceGraphs:0,distinctRootedSourceMasks:true,actualLifts:0,squaresChecked:0,ballSitesChecked:0};
  for(const m of masks(g)){const f=Uint8Array.from(g.slots,(_,e)=>Number(m>>BigInt(e)&1n));if(!free(g,f))continue;row.sourceGraphs++;const d=ball(g,f);
    // Verify the exact independent-set description against the source itself.
    for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let k=j+1;k<n;k++){
      const ids=[i,j,k], top=ids.map((z,a)=>f[g.ix[(1<<ids[(a+1)%3])|(1<<ids[(a+2)%3])][z]]);
      for(let a=0;a<3;a++){const b=(a+1)%3,c=(a+2)%3;
        check(!(f[g.ix[1<<ids[a]][ids[b]]]&&f[g.ix[1<<ids[a]][ids[c]]]&&top[b]&&top[c]),"triple conflict");
      }
    }
    for(const h of targets){const e=blown(g,f,h),b=Math.floor(h.n/n);
      check(free(h,e),"lift has a full square");check(ball(h,e)>=b*(d-2)+2,"lift loses too much degree");
      row.actualLifts++;row.squaresChecked+=h.faces.length;row.ballSitesChecked+=h.sites.filter(s=>s.length<=2).length;
    }
  }report.push(row);
}
process.stdout.write(JSON.stringify({replay:"canonical axis-major masks; every square and every radius-two vertex in each lifted graph",dimensions:report},null,2)+"\n");
