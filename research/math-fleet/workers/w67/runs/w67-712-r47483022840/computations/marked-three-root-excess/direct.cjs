function certify(input,flags){
 const hist={},kept=[],sizes=[0,0,0,0],byProfile={},codes=Array.from({length:15},()=>Array.from({length:15},()=>new Uint8Array(15)));let seen=0,profiles=0,cuts=0;
 for(let p=0;p<23712;p++){const E=[],deg=Array(15).fill(0),cp=Array.from({length:15},()=>Array(15).fill(0));let at=456*p;
 for(let a=0;a<15;a++)for(let b=a+1;b<15;b++)for(let c=b+1;c<15;c++){const s=input[at++]-48;if(s!==0&&s!==1)throw Error('nonbinary entry');codes[a][b][c]=s;if(s){E.push([a,b,c]);for(const x of [a,b,c])deg[x]++;for(const [u,v] of [[a,b],[b,c],[a,c]])cp[u][v]=++cp[v][u];}}
 if(E.length!==273||input[at]!==10)throw Error('corrupt input family');const edge=(i,j,k)=>{const d=[i,j,k].sort((x,y)=>x-y);return codes[d[0]][d[1]][d[2]];};
 for(let s=0;s<15;s++)for(let t=s+1;t<15;t++){if(cp[s][t]>10)throw Error('unexpected codegree');if(cp[s][t]!==10)continue;
 const ix=seen++,good=[p,s,t,deg[s],deg[t],273-deg[s]-deg[t]+10];if(good.some((x,j)=>x!==flags[ix][j]))throw Error('incomplete supplied flag list');const Q=Array.from({length:15},(_,x)=>x).filter(q=>q!==s&&q!==t),C=Q.map(q=>edge(s,t,q));
 for(let exc=-1;exc<13;exc++){profiles++;
 const cap=Array.from({length:13},()=>Array(13).fill(0));let total=0,negative=false;
 for(let i=0;i<13;i++)for(let j=i+1;j<13;j++){const upper=Math.min(2,9+Number(Boolean(C[i]||C[j]))+(i===exc)+(j===exc)-cp[Q[i]][Q[j]]);cap[i][j]=cap[j][i]=upper;total+=upper;if(upper<0)negative=true;}
 const room=Q.map((q,i)=>deg[q]+2+(C[i]?3:5)+cap[i].reduce((a,b)=>a+b,0)-(C[i]?80:82)-(i===exc));
 if(negative||total<133||room.some(x=>x<0)){cuts++;continue;}
 const why=Array.from({length:13},()=>Array(13).fill(-1));
 for(let i=0;i<13;i++)for(let j=i+1;j<13;j++)for(let k=j+1;k<13;k++){if(!edge(Q[i],Q[j],Q[k]))continue;const r=[i,j,k];if(r.some((u,z)=>{const v=r[(z+1)%3];return cap[u][v]!==2||room[u]&&room[v];}))continue;for(let z=0;z<3;z++){const u=r[z],v=r[(z+1)%3];why[u][v]=why[v][u]=r[(z+2)%3];}}
 let quartet;for(let i=0;i<13&&!quartet;i++)for(let j=i+1;j<13&&!quartet;j++)for(let k=j+1;k<13&&!quartet;k++)for(let l=k+1;l<13&&!quartet;l++){const r=[i,j,k,l];if(r.every((u,z)=>r.slice(z+1).every(v=>why[u][v]>=0)))quartet=r;}
 if(!quartet)throw Error('missing four-colour obstruction');const evidence=[];for(let k=0;k<4;k++)for(let l=k+1;l<4;l++){const u=quartet[k],v=quartet[l];evidence.push([Q[u],Q[v],Q[why[u][v]]]);}
 kept.push({flagIndex:ix,rootPair:[s,t],parent:p,excessLabel:exc<0?null:Q[exc],capacity:total,quartet:quartet.map(i=>Q[i]),edges:evidence});
 }
 }}
 if(seen!==flags.length||seen!==36135||kept.length!==8)throw Error('incomplete final predicate');
 return {parents:23712,flags:seen,profiles,cuts,cliques:kept};
}
module.exports={certify};
