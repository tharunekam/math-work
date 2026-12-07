function restore170(system) {
 const R=system.R,H=system.H,n=12,N=4096,full=4095;
 const pc=new Uint8Array(N);for(let i=1;i<N;i++)pc[i]=1+pc[i&(i-1)];
 const S=Array.from({length:n},(_,v)=>v),triples=[];
 for(let i=0;i<n;i++)for(let j=0;j<i;j++)for(let k=0;k<j;k++){const t=1<<i|1<<j|1<<k;if(H.includes(t))continue;if(S.some(v=>(t>>v&1)&&(R[v]&(t^(1<<v)))===(t^(1<<v))))continue;triples.push([i,j,k]);}
 if(triples.length!==130||H.length!==6)throw Error("bad parent");
 const h=S.map(i=>H.filter(t=>t>>i&1).length),r=S.map(i=>triples.filter(t=>t.includes(i)).length-h[i]);
 const parents=S.map(i=>S.reduce((m,u)=>m|((R[u]>>i&1)<<u),0));
 const source=R.map(m=>pc[m]),f=new Uint8Array(N);for(let i=1;i<N;i++){const bit=i&-i;f[i]=f[i^bit]+source[31-Math.clz32(bit)];}
 const stats={incoming:0,forkBudget:0,markCompatibleIO:0,possibleRepairs:0,repairNonfork:0,complete:0},accepted=[];
 for(let I=0;I<N;I++){stats.incoming++;
 for(let d=0;d<=7;d++){if(f[I]+d*(d-1)/2!==23||pc[I]+d>n)continue;stats.forkBudget++;
 const baseline=S.map(i=>r[i]-26-pc[parents[i]&I]-(I>>i&1)*source[i]);
 let need=0,allowed=0,ok=true;for(let i=0;i<n;i++){
 const g=baseline[i],loOK=g>=0&&g<=8,selected=g-(d-1),hiOK=!(I>>i&1)&&selected>=0&&selected<=8;
 if(!loOK&&!hiOK){ok=false;break;}if(!loOK)need|=1<<i;if(hiOK)allowed|=1<<i;
 }if(!ok||pc[need]>d||pc[allowed]<d)continue;
 const free=allowed^need;
 for(let sub=free;;sub=(sub-1)&free){if(pc[sub]+pc[need]===d){const O=sub|need;
 const g=baseline.map((v,i)=>v-(O>>i&1)*(d-1)),odd=S.filter(i=>g[i]%2);
 let exceptional=[];if(odd.length===2)exceptional=[odd];else if(!odd.length)exceptional=S.filter(i=>g[i]>=2).map(i=>[i,i]);
 for(const ex of exceptional){const s=S.map(i=>(ex[0]===i?1:0)+(ex[1]===i?1:0)),b=g.map((a,i)=>(a-s[i])/2);
 if(b.some((q,i)=>q<0||q>3||q+h[i]>Math.min(4+2*s[i],5+s[i])))continue;
 const marks=[],incident=S.filter(i=>b[i]>0),pairs=[];
 for(const i of incident)for(const j of incident)if(j<i)pairs.push([i,j]);
 const chosen=[];function finish(k){if(chosen.length===3){if(b.every(v=>v===0))marks.push(chosen.slice());return;}
 for(let p=k;p<pairs.length;p++){const [i,j]=pairs[p];if(b[i]===0||b[j]===0)continue;b[i]--;b[j]--;chosen.push(pairs[p]);finish(p+1);chosen.pop();b[i]++;b[j]++;}}
 finish(0);
 if(!marks.length)continue;stats.markCompatibleIO++;
 const link=S.map(i=>full^(1<<i));for(let i=0;i<n;i++)for(let j=0;j<i;j++){const pair=1<<i|1<<j;if((pair&O)===pair||(I>>i&1)&&(R[i]>>j&1)||(I>>j&1)&&(R[j]>>i&1)){link[i]^=1<<j;link[j]^=1<<i;}}
 for(const holes of marks){stats.possibleRepairs++;if(holes.some(([i,j])=>!(link[i]>>j&1)))continue;stats.repairNonfork++;
 for(const [i,j]of holes){link[i]^=1<<j;link[j]^=1<<i;}
 const tetra=triples.some(([i,j,k])=>(link[i]>>j&1)&&(link[i]>>k&1)&&(link[j]>>k&1));if(!tetra){stats.complete++;accepted.push({I,O,holes,s});}
 for(const [i,j]of holes){link[i]^=1<<j;link[j]^=1<<i;}
 }
 }
 }if(!sub)break;}
 }}
 return {stats,accepted};
}
module.exports={restore170};
