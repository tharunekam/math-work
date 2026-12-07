function buildMarkedLP(row,shape,Pcurve){
 const [q,d,f,h,b,U,V,a,z]=row,[j,t,s,w,p,r,y,mu,mv]=shape,counts=[14-j-t+s-y,j-s-p,t-s-r,s-w,y,p,r,w],E=[],P=[],vars=[],caps=[],obj=[],A=[],B=[],labels=[];
 const M=[0,0,0,1,3,7,14,23,36,54,75,102,136,174,220,275,335,405],C=(n,k)=>k<0||k>n?0:k===0?1:k===1?n:k===2?n*(n-1)/2:n*(n-1)*(n-2)/6;
 const mult=T=>{let v=1;for(const x of new Set(T))v*=C(counts[x],T.filter(k=>k===x).length);return v;},add=(x,cap,goal)=>{const k=vars.length;vars.push(x);caps.push(cap);obj.push(goal);return k;};
 for(let i=0;i<8;i++)for(let j=i;j<8;j++){const cap=mult([i,j]);if(!cap)continue;let pair={i,j,cap,u:-1,v:-1};if(!(i&j&1))pair.u=add(['u',i,j],cap,0);if(!(i&j&2))pair.v=add(['v',i,j],cap,0);P.push(pair);
 for(let k=j;k<8;k++){const n=mult([i,j,k]);if(n)E.push({i,j,k,cap:n,id:add(['e',i,j,k],n,1)});}}
 function inequality(list,lim,label){const a=new Float64Array(vars.length);for(const [id,c] of list)if(id>=0)a[id]+=c;A.push(a);B.push(lim);labels.push(label);}
 for(let i=0;i<vars.length;i++)inequality([[i,1]],caps[i],'capacity '+i);for(const [side,max] of [['u',mu],['v',mv]])inequality(P.filter(e=>e[side]>=0).map(e=>[e[side],1]),max,'total missing '+side);
 for(const e of P)if((e.i&e.j&4)&&e.u>=0&&e.v>=0)inequality([[e.u,-1],[e.v,-1]],-e.cap,'old uv');
 for(const e of E){const g=[e.i,e.j,e.k],pairs=[[g[0],g[1],g[2]],[g[0],g[2],g[1]],[g[1],g[2],g[0]]];for(const [side,bit] of [['u',1],['v',2]]){if(g.filter(i=>i&bit).length>=2)continue;let co=[[e.id,1]],seen=new Set();for(const [a,b,k] of pairs){if(seen.has(a+8*b))continue;seen.add(a+8*b);const p=P.find(v=>v.i===a&&v.j===b);co.push([p[side],-(counts[k]-(a===k)-(b===k))]);}inequality(co,0,'triangle '+side);}}
 const types=counts.map((n,i)=>n?i:-1).filter(i=>i>=0);
 for(let mask=1;mask<1<<types.length;mask++){const selected=new Set(types.filter((_,i)=>mask>>i&1)),n=[...selected].reduce((s,i)=>s+counts[i],0),et=E.filter(e=>[e.i,e.j,e.k].every(x=>selected.has(x))).map(e=>[e.id,1]),pt=P.filter(p=>selected.has(p.i)&&selected.has(p.j)),x=[...selected].reduce((s,i)=>s+(i&4?counts[i]:0),0);
 for(let u=0;u<=1;u++)for(let v=0;v<=1;v++){const co=et.slice();let rem=u*v*x;for(const g of pt)for(const [enable,side] of [[u,'u'],[v,'v']])if(enable&&g[side]>=0){rem+=g.cap;co.push([g[side],-1]);}inequality(co,M[n+u+v]-rem,'deletion '+mask+'/'+u+'/'+v);}
 }
 const Cn=(n,k)=>{if(k<0||k>n)return 0;let result=1;for(let i=1;i<=k;i++)result=result*(n+1-i)/i;return result;};
 const P34=P.find(g=>g.i===3&&g.j===4),P44=P.find(g=>g.i===4&&g.j===4),E344=E.find(g=>g.i===3&&g.j===4&&g.k===4);if(P34&&P44&&E344){const k=counts[3],y=counts[4];inequality([[E344.id,1],[P34.u,1-y],[P34.v,1-y],[P44.u,-k],[P44.v,-k]],-k*P44.cap,'simultaneous links');}
 const taken=Array(8).fill(0);
 function boundSub(i,n){if(i<types.length){const t=types[i];for(let z=0;z<=counts[t];z++){taken[t]=z;boundSub(i+1,n+z);}return;}
 if(n<12||types.every(t=>!taken[t]||taken[t]===counts[t]))return;
 const mult=items=>{const used=Array(8).fill(0);for(const m of items)used[m]++;let w=1;for(const g of types)w*=Cn(counts[g]-used[g],taken[g]-used[g]);return w;},ways=mult([]),et=E.map(e=>[e.id,mult([e.i,e.j,e.k])]).filter(t=>t[1]),pt=P.map(p=>[p,mult([p.i,p.j])]).filter(t=>t[1]);const xx=types.reduce((s,g)=>s+(g&4?taken[g]:0),0);
 for(let u=0;u<=1;u++)for(let v=0;v<=1;v++){if(n+u+v<4)continue;let co=et.slice(),rem=u*v*xx*ways;for(const [g,weight] of pt)for(const [enable,side] of [[u,'u'],[v,'v']])if(enable&&g[side]>=0){rem+=g.cap*weight;co.push([g[side],-weight]);}inequality(co,M[n+u+v]*ways-rem,'sample '+taken.join('')+'/'+u+'/'+v);}
 }boundSub(0,0);
 const Pcap=(N,X)=>Pcurve[N]?.[X]??M[N];
 const tops=(l,lim)=>{let s=0;for(const [rate,num] of l.sort((a,b)=>b[0]-a[0])){const k=Math.min(lim,num);s+=rate*k;lim-=k;if(!lim)break;}return s;};
 function rooted(i,n){
 if(i<types.length){const g=types[i];for(let z=0;z<=counts[g];z++){taken[g]=z;rooted(i+1,n+z);}return;}if(!n||n<12&&!types.every(t=>!taken[t]||taken[t]===counts[t]))return;
 const mult=items=>{const used=Array(8).fill(0);for(const g of items)used[g]++;let m=1;for(const g of types)m*=Cn(counts[g]-used[g],taken[g]-used[g]);return m;},
 ways=mult([]),et=E.map(e=>[e.id,mult([e.i,e.j,e.k])]).filter(t=>t[1]),pt=P.map(p=>[p,mult([p.i,p.j])]).filter(t=>t[1]),x=types.reduce((s,g)=>s+(g&4?taken[g]:0),0),
 holeMax=tops(pt.map(([p,v])=>[v,p.cap]),h),rootWW=C(n,2)*ways-holeMax,rootU=types.reduce((x,g)=>x+taken[g]*(1+Number(!!(g&1)))*ways,0)-tops(types.filter(g=>!(g&1)).map(g=>[mult([g]),counts[g]]),j-(a-14)),
 rootV=types.reduce((x,g)=>x+taken[g]*(1+Number(!!(g&2)))*ways,0)-tops(types.filter(g=>!(g&2)).map(g=>[mult([g]),counts[g]]),t-(z-14));
 for(let u=0;u<=1;u++)for(let v=0;v<=1;v++){const N=n+u+v,co=et.slice();let rem=u*v*x*ways;for(const [g,vv] of pt)for(const [en,id] of [[u,'u'],[v,'v']])if(en&&g[id]>=0){rem+=g.cap*vv;co.push([g[id],-vv]);}
 if(u*v&&N>=14)inequality(co,Pcap(N,x)*ways-rem,'uv cap');
 const rootStuff=rootWW+u*rootU+v*rootV+u*v*b*ways;
 let cap1=2*M[N+1];if(u*v)cap1=(2-b)*Math.min(M[N+1],Pcap(N+1,x))+b*Math.min(M[N+1],Pcap(N+1,x+1));
 if(N+1<=17)inequality(co.map(([p,a])=>[p,2*a]),cap1*ways-2*rem-rootStuff,'one marked root');
 if(N+2<=17){const cap2=Math.min(M[N+2],Pcap(N+2,n),u*v?Pcap(N+2,x+b):M[N+2]);inequality(co,cap2*ways-rem-rootStuff-n*ways,'two marked roots');}
 }}rooted(0,0);
 for(const g of types){const neg=E.map(e=>[e.id,-[e.i,e.j,e.k].filter(k=>k===g).length]).filter(x=>x[1]);let credit=0;for(const p of P){const n=Number(p.i===g)+Number(p.j===g);for(const side of ['u','v'])if(p[side]>=0&&n){credit+=p.cap*n;neg.push([p[side],n]);}}
 const maxHole=(g&3)===3?Math.min(2,h?counts[g]:0)*h:0;const base=14+Number(!!(g&4))+2+Number(!!(g&1))+Number(!!(g&2));
 inequality(neg,(base-79)*counts[g]+credit+maxHole,'minimum physical degree '+g);}
 inequality(E.map(e=>[e.id,-1]),-d,'ordinary W target');return {A,b:B,c:obj.map(()=>0),upper:caps,labels};
}
function dualFeas(A,b,n){
 const m=b.length,d=Array.from({length:m+2},()=>new Float64Array(n+2)),basic=Array.from({length:m},(_,i)=>n+i),non=Array.from({length:n+1},(_,j)=>j),ep=1e-9;non[n]=-1;for(let i=0;i<m;i++){for(let j=0;j<n;j++)d[i][j]=A[i][j];d[i][n]=-1;d[i][n+1]=b[i];}d[m+1][n]=1;
 function pivot(r,s){let inv=1/d[r][s];for(let i=0;i<m+2;i++){if(i===r)continue;const f=d[i][s]*inv;if(f){for(let j=0;j<=n+1;j++)if(j!==s)d[i][j]-=f*d[r][j];d[i][s]=-f;}}for(let j=0;j<=n+1;j++)if(j!==s)d[r][j]*=inv;d[r][s]=inv;[basic[r],non[s]]=[non[s],basic[r]];}
 let lo=0;for(let i=1;i<m;i++)if(b[i]<b[lo])lo=i;if(b[lo]>=-ep)return null;pivot(lo,n);const t=m+1;
 for(let loop=0;loop<6000;loop++){let s=0;for(let j=1;j<=n;j++)if(d[t][j]<d[t][s]-ep||(Math.abs(d[t][j]-d[t][s])<=ep&&non[j]<non[s]))s=j;if(d[t][s]>=-ep){if(d[t][n+1]>=-ep)return null;const cert=[];for(let j=0;j<=n;j++){const k=non[j]-n,v=Math.round(1000000*d[t][j]);if(k>=0&&k<m&&v>0)cert.push([k,v]);}return cert;}
 let r=-1;for(let i=0;i<m;i++){if(d[i][s]<=ep)continue;const z=d[i][n+1]/d[i][s];if(r<0||z<d[r][n+1]/d[r][s]-ep||Math.abs(z-d[r][n+1]/d[r][s])<=ep&&basic[i]<basic[r])r=i;}if(r<0)throw Error('unbounded phase I');pivot(r,s);}throw Error('phase I iteration limit');}
function verifyFarkas(m,cert){const residual=new Float64Array(m.c.length);let b=0;for(const [i,v] of cert){if(!Number.isInteger(v)||v<0)throw Error('invalid dual');b+=m.b[i]*v;for(let j=0;j<residual.length;j++)residual[j]-=m.A[i][j]*v;}for(let j=0;j<residual.length;j++)if(residual[j]>0)b+=residual[j]*m.upper[j];if(!Number.isSafeInteger(b))throw Error('large dual');return b;}
function solveRange(rows,P,lo,hi){const out=[];for(let i=lo;i<Math.min(hi,rows.length);i++){const a=rows[i],m=buildMarkedLP(a.row,a.shape,P);try{const cost=dualFeas(m.A,m.b,m.c.length),bound=cost?verifyFarkas(m,cost):0;out.push(bound<0?[i,bound,cost]:[i]);}catch(error){out.push([i,null,error.message]);}}return out;}
module.exports={buildMarkedLP,dualFeas,verifyFarkas,solveRange};
