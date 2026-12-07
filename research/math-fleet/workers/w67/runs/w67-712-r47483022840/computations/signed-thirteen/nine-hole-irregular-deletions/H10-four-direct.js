function terminalDirect(system,oldE,fullE=170){
 const n=12,F=4095,pop=new Uint8Array(4096);for(let i=1;i<=F;i++)pop[i]=1+pop[i&(i-1)];const V=Array.from({length:n},(_,i)=>i),O=system.R,H=system.H,popV=m=>V.filter(i=>m>>i&1),triples=[],h=V.map(v=>H.filter(t=>t>>v&1).length);
 for(let t=0;t<=F;t++)if(pop[t]===3&&!H.includes(t)&&popV(t).every(v=>(O[v]&(t^(1<<v)))!==(t^(1<<v))))triples.push(popV(t));
 if(triples.length!==oldE||H.length!==oldE-124)throw Error("inconsistent old system");const r=V.map(v=>triples.filter(t=>t.includes(v)).length-h[v]);
 const s=new Uint8Array(4096);for(let i=1;i<=F;i++){const b=i&-i;s[i]=s[i^b]+pop[O[31-Math.clz32(b)]];}
 const newH=fullE-161-H.length,forks=66-(fullE-oldE)-newH,stats={IO:0,matched:0,repairs:0,accepted:0};
 for(let J=0;J<=F;J++){const d=pop[J];if(d*(d-1)/2>forks)continue;for(let I=F^J;;I=(I-1)&(F^J)){stats.IO++;
 if(s[I]+d*(d-1)/2===forks){stats.matched++;const link=V.map(()=>0),vdeg=Array(n).fill(0);
 for(let a=0;a<n;a++)for(let b=0;b<a;b++){const pair=1<<a|1<<b;if((J&pair)===pair||(I>>a&1)&&(O[a]>>b&1)||(I>>b&1)&&(O[b]>>a&1))continue;link[a]|=1<<b;link[b]|=1<<a;vdeg[a]++;vdeg[b]++;}
 const g=vdeg.map((a,i)=>a+r[i]-37);if(g.every(a=>a>=0&&a<=2+2*newH)){const allowed=[];for(let a=0;a<n;a++)for(let b=0;b<a;b++)if(g[a]>=2&&g[b]>=2&&(link[a]>>b&1))allowed.push([a,b]);
 const deg=Array(n).fill(0),mark=[];function go(start){if(mark.length===newH){for(const x of V){const slack=g[x]-2*deg[x],inc=h[x]+deg[x];
 if(slack<0||slack>2)return;if(fullE===170&&(inc>Math.min(4+2*slack,5+slack)||slack===0&&(inc<1||inc>3)))return;
 if(fullE===171&&(37+slack+inc<39||inc>Math.min(5+2*slack,6+slack)||slack===0&&inc>4))return;}
 stats.repairs++;for(const [a,b]of mark){link[a]^=1<<b;link[b]^=1<<a;}const good=!triples.some(([a,b,c])=>(link[a]>>b&1)&&(link[b]>>c&1)&&(link[c]>>a&1));stats.accepted+=+good;
 for(const [a,b]of mark){link[a]^=1<<b;link[b]^=1<<a;}return;}
 for(let p=start;p<allowed.length;p++){const [a,b]=allowed[p];deg[a]++;deg[b]++;mark.push(allowed[p]);go(p+1);mark.pop();deg[a]--;deg[b]--;}}
 go(0);}
 }if(!I)break;}}
 return stats;
}
module.exports={terminalDirect};