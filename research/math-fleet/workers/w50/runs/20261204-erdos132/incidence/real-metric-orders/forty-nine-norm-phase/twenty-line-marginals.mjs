export function profiles(n){const all=[];function rec(v,s){if(v.length===6){if(s>=0&&s<=7)take([...v,s]);return;}for(let i=Math.max(0,s-7*(6-v.length));i<=Math.min(s,7);i++)rec([...v,i],s-i);}
 const by=new Map();function take(a){const b=a.map(m=>m-3),q=[0,1,2].map(j=>b.reduce((u,x,i)=>u+x*b[(i+j)%7],0)),k=q.join();if(!by.has(k)){const o={q,b,rows:[]};by.set(k,o);all.push(o);}by.get(k).rows.push(a);}
 rec([],n);return all;}
export function restrictRows(q,all,n){const rm=(n-21)**2,mn=21-n;const waves=[[10000,6235,-2225,-9010,-9010,-2225,6235],[10000,-2225,-9010,6235,6235,-9010,-2225],[10000,-9010,6235,-2225,-2225,6235,-9010]],wt=waves.map(v=>[0,1,2,3].map(k=>(k?2:1)*v.reduce((n,x,i)=>n+x*v[(i+k)%7],0))),four=[...q,(4*rm-q[0])/2-q[1]-q[2]];return all.filter(o=>{const [r,a,b]=o.q;const z=[r,a,b,(rm-r)/2-a-b];return r<=q[0]-3*mn&&wt.every(w=>w.reduce((t,c,i)=>t+c*(four[i]-z[i]),0)>=0);});}
export function quartets(q,all,n){const poss=restrictRows(q,all,n);const key=(a,b,c)=>a*40000+(b+100)*200+c+100;
 const pair=new Map();for(let i=0;i<poss.length;i++)for(let j=i;j<poss.length;j++){const x=poss[i].q,y=poss[j].q;if(x[0]+y[0]>q[0]-2*(21-n))continue;
 const k=key(x[0]+y[0],x[1]+y[1],x[2]+y[2]);if(!pair.has(k))pair.set(k,[]);pair.get(k).push([i,j]);}
 let groups=[],rows=0;for(let i=0;i<poss.length;i++)for(let j=i;j<poss.length;j++){const x=poss[i].q,y=poss[j].q;
 for(const [a,b] of pair.get(key(q[0]-x[0]-y[0],q[1]-x[1]-y[1],q[2]-x[2]-y[2]))||[])if(a>=j){groups.push([poss[i],poss[j],poss[a],poss[b]]);rows+=poss[i].rows.length*poss[j].rows.length*poss[a].rows.length*poss[b].rows.length;}}
 return {poss:poss.length,groups,rows};}
