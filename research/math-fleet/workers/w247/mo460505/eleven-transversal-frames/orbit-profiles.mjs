function c11matrices(t,allowed="AB",limit=10000){const n=13-t,prof=[];if(allowed.includes('A')&&t<=3)prof.push([0,0,0,0,0,...Array(3-t).fill(1),2,2,2,2,2]);if(allowed.includes('B')&&t<=6)prof.push([0,0,0,0,...Array(6-t).fill(1),2,2,3]);const empty=Array(n).fill(0),rows=[],out=[];let nodes=0,trunc=false;
 function fill(sums,partition){if(trunc)return;nodes++;if(rows.length===5){const cur=sums.map(v=>6-v),ord=cur.slice().sort((a,b)=>a-b);if(!prof.some(v=>v.join(',')===ord.join(','))||rows.some(r=>r.reduce((z,x,j)=>z+x*cur[j],0)!==11-t))return;out.push([...rows.map(q=>q.slice()),cur]);if(out.length>=limit)trunc=true;return;}
 for(const p of prof){const counts=[0,0,0,0];p.forEach(x=>counts[x]++);let v=Array(n).fill(0),partial=Array(rows.length).fill(0);
 function row(j){if(j===n){if(partial.some(z=>z!==11-t))return;let R=[],group=0;for(let k=0;k<n;k++){if(k&&(partition[k]!==partition[k-1]||v[k]!==v[k-1]))group++;R.push(group);}rows.push(v.slice());fill(sums.map((q,i)=>q+v[i]),R);rows.pop();return;}
  const lb=j&&partition[j]===partition[j-1]?v[j-1]:0;for(let k=lb;k<=3;k++)if(counts[k]&&sums[j]+k<=6&&sums[j]+k+3*(5-rows.length)>=6){if(rows.some((r,i)=>partial[i]+k*r[j]>11-t))continue;counts[k]--;v[j]=k;for(let i=0;i<rows.length;i++)partial[i]+=k*rows[i][j];row(j+1);for(let i=0;i<rows.length;i++)partial[i]-=k*rows[i][j];counts[k]++;if(trunc)return;}
 }row(0);}}
 fill(empty,empty);return{nodes,trunc,out};}
function canonOrbitMatrix(M){const n=M[0].length;let min=null;function rec(per,rest){if(rest.length){for(const i of rest)rec([...per,i],rest.filter(j=>j!==i));return;}const k=Array.from({length:n},(_,j)=>per.map(r=>M[r][j]).join('')).sort().join(',');if(min===null||k<min)min=k;}rec([],[0,1,2,3,4,5]);return min.split(',').map(s=>Array.from(s).map(Number));}
function fastMatrices(raw){const P=[];function perm(r,z){if(!z.length){P.push(r);return;}for(const x of z)perm([...r,x],z.filter(h=>h!==x));}perm([],[0,1,2,3,4,5]);const key=(A,g)=>A[0].map((_,j)=>g.map(r=>A[r][j]).join('')).sort().join(',');const seen=new Set,all=[];for(const A of raw){if(seen.has(key(A,P[0])))continue;const s=new Set(P.map(g=>key(A,g)));for(const h of s)seen.add(h);all.push({m:[...s].sort()[0].split(',').map(q=>Array.from(q).map(Number)),n:s.size});}if(seen.size!==raw.length)throw Error('unexpected inequivalence');return all;}
function affineSets(n){const v=[],hold=new Set,row=[];function rec(i){if(row.length===n){if(hold.has(row.join(',')))return;const o=new Set;for(let u=1;u<11;u++)for(let s=0;s<11;s++)o.add(row.map(x=>(u*x+s)%11).sort((a,b)=>a-b).join(','));for(const z of o)hold.add(z);v.push({r:row.slice(),size:o.size});return;}for(let k=i;k<=11-n+row.length;k++){row.push(k);rec(k+1);row.pop();}}rec(0);return v;}
function fiveData(M){
 const Q=[],seen=new Set;for(let a=0;a<9;a++)for(let b=a+1;b<10;b++)for(let c=b+1;c<11;c++){const v=[a,b,c],ds=new Set;for(let j=0;j<3;j++)for(let i=0;i<j;i++){let d=v[j]-v[i];ds.add(Math.min(d,11-d));}if(ds.size!==3)continue;let trans=v.map(z=>v.map(x=>(x-z+11)%11).sort((a,b)=>a-b)).sort((p,q)=>p[1]-q[1]||p[2]-q[2])[0],key=trans.join(',');if(seen.has(key))continue;seen.add(key);Q.push({q:trans,other:[1,2,3,4,5].filter(q=>!ds.has(q))});}
 const profiles=Array.from({length:6},(_,l)=>Q.flatMap(v=>[v.other,v.other.slice().reverse()].map(os=>{let n=0;return M.map(row=>row[l]===3?v.q:row[l]===2?[0,os[n++]]:row[l]===1?[0]:[]);})));return profiles;
}
function pairFiveProfiles(A,B,allowed,all=false){
 const rect=[],rows=[];for(let i=0;i<8;i++)if(A[i].length&&B[i].length){let value=0;for(let x of A[i])for(let y of B[i]){let p=1<<((y-x+11)%11);if(value&p)return all?[]:false;value|=p;}const opts=[];for(let j=0;j<11;j++){if(!(value&~allowed))opts.push([j,value]);value=((value<<1)&2047)|(value>>10);}if(!opts.length)return all?[]:false;rect.push(opts);rows.push(i);}
 const ans=[],save=[];function rec(i,m){if(i===rect.length){if(m===allowed){ans.push(save.slice());return true;}return false;}for(const[h,v]of rect[i])if(!(m&v)){save.push([rows[i],h]);let ok=rec(i+1,m|v);save.pop();if(ok&&!all)return true;}return false;}rec(0,0);return all?ans:ans.length>0;
}
function buildFiveAllowed(M){
 const V=fiveData(M),masks=[];for(let i=1;i<8;i++)for(let j=i+1;j<9;j++)for(let k=j+1;k<10;k++)for(let l=k+1;l<11;l++)masks.push(1|1<<i|1<<j|1<<k|1<<l);
 const table=Array.from({length:6},()=>Array.from({length:6},()=>new Map)),sets=Array.from({length:6},()=>Array.from({length:6},()=>Array.from({length:20},()=>[]))),perm=new Map;
 for(let m of masks){const options=[],v=Array.from({length:10},(_,i)=>i+1).filter(i=>m>>i&1);function rec(p,rest){if(!rest.length){options.push(p);return;}for(const x of rest)rec([...p,x],rest.filter(y=>y!==x));}rec([0],v);perm.set(m,options);}
 for(let i=0;i<6;i++)for(let j=0;j<6;j++)if(i!==j){for(let m of masks){const r=new Uint32Array(20);let ok=false;
  for(let a=0;a<20;a++)for(let b=0;b<20;b++)if(pairFiveProfiles(V[i][a],V[j][b],2047^m)){r[a]|=1<<b;ok=true;}
  if(ok){table[i][j].set(m,r);for(let s=0;s<20;s++)if(r[s])sets[i][j][s].push(m);}}}
 return{V,table,sets,perm};
}
function unrestrictedFive(L,T,initialProfile=-1,cap=1e8){
 const ord=[0,2,5,4,1,3],vec=Array(6).fill(null),ids=Array(6).fill(-1),counts=[0,0,0,0,0,0,0],results=[];let stopped=false,steps=0;
 vec[0]=[0,0,0,0,0];vec[2]=T.slice();
 function diff(x,y){let m=0;for(let q=0;q<5;q++){const bit=1<<((y[q]-x[q]+11)%11);if(m&bit)return 0;m|=bit;}return m;}
 function rec(depth){counts[depth]++;if(depth===6){results.push({vec:vec.map(r=>r.slice()),ids:ids.slice()});if(results.length>=10000)stopped=true;return;}
  const old=ord[depth-1],u=ord[depth],v=vec[old],qp=ids[old];
  for(const m of L.sets[old][u][qp]){let init=L.table[old][u].get(m)[qp];for(const s of L.perm.get(m)){steps++;if(steps>cap){stopped=true;return;}
    const x=[0,(v[1]+s[1])%11,(v[2]+s[2])%11,(v[3]+s[3])%11,(v[4]+s[4])%11];let allowed=init;
    for(let j=0;j<depth-1;j++){const o=ord[j],d=diff(vec[o],x);if(!d){allowed=0;break;}const h=L.table[o][u].get(d);if(!h||!(allowed&=h[ids[o]])){allowed=0;break;}}
    if(!allowed)continue;vec[u]=x;for(let a=allowed;a;a&=a-1){ids[u]=31-Math.clz32(a&-a);rec(depth+1);if(stopped)return;}}
  }}
 const mask=T.reduce((v,i)=>v|1<<i,0),r=L.table[0][2].get(mask);if(r)for(let a=0;a<20;a++)if(initialProfile<0||initialProfile===a)for(let q=r[a];q;q&=q-1){ids[0]=a;ids[2]=31-Math.clz32(q&-q);rec(2);if(stopped)break;}
 return{T,initialProfile,counts,steps,stopped,results};
}
function fiveDomainCheck(L,T){
 const mask=v=>{let r=0;for(const x of v){if(r>>x&1)return 0;r|=1<<x;}return r;},diff=(a,b)=>mask(a.map((z,i)=>(b[i]-z+11)%11)),Z=[0,0,0,0,0],left=[1,3,4,5],sequences=[];for(let a=1;a<11;a++)for(let b=1;b<11;b++)for(let c=1;c<11;c++)for(let d=1;d<11;d++){const x=[0,a,b,c,d];if(mask(x))sequences.push(x);}
 const h=L.table[0][2].get(mask(T));let settings=0,partial=0,pathcount=0,census=[],witness=[];
 if(h)for(let a=0;a<20;a++)for(let b=0;b<20;b++)if(h[a]>>b&1){settings++;let pools=left.map(j=>{const f=[];for(const x of sequences){let m=mask(x),n=diff(T,x);if(!n)continue;const g=L.table[0][j].get(m),v=L.table[2][j].get(n);if(!g||!v)continue;for(let r=g[a]&v[b];r;r&=r-1)f.push({x,j,s:31-Math.clz32(r&-r)});}return f;});
 census.push(pools.map(q=>q.length));pools.sort((p,q)=>p.length-q.length);const selected=[];
 function join(queue){partial++;if(!queue.length){pathcount++;witness.push(selected.slice());return;}const [pool,...more]=queue;for(const x of pool){const reduced=more.map(dom=>dom.filter(y=>{let r=L.table[x.j][y.j].get(diff(x.x,y.x));return r&&(r[x.s]>>y.s&1);}));if(reduced.some(v=>!v.length))continue;selected.push(x);join(reduced);selected.pop();}}
 join(pools);}
 return {T,settings,domainRows:census,nodes:partial,solutions:pathcount,witness};
}
function pairKProfiles(A,B,allowed,all=false){
 const rect=[],rows=[];for(let i=0;i<A.length;i++)if(A[i].length&&B[i].length){let value=0;for(let x of A[i])for(let y of B[i]){let p=1<<((y-x+11)%11);if(value&p)return all?[]:false;value|=p;}const opts=[];for(let j=0;j<11;j++){if(!(value&~allowed))opts.push([j,value]);value=((value<<1)&2047)|(value>>10);}if(!opts.length)return all?[]:false;rect.push(opts);rows.push(i);}
 const ans=[],save=[];function rec(i,m){if(i===rect.length){if(m===allowed){ans.push(save.slice());return true;}return false;}for(const[h,v]of rect[i])if(!(m&v)){save.push([rows[i],h]);let ok=rec(i+1,m|v);save.pop();if(ok&&!all)return true;}return false;}rec(0,0);return all?ans:ans.length>0;
}
function buildKAllowed(M,count){
 const V=fiveData(M),sets=[],v=[0];function rec(i){if(v.length===count){sets.push(v.reduce((s,x)=>s|1<<x,0));return;}for(let j=i;j<=11-(count-v.length);j++){v.push(j);rec(j+1);v.pop();}}rec(1);
 const table=Array.from({length:6},()=>Array.from({length:6},()=>new Map));
 for(let i=0;i<6;i++)for(let j=0;j<6;j++)if(i!==j)for(let m of sets){const r=new Uint32Array(20);let ok=false;
 for(let a=0;a<20;a++)for(let b=0;b<20;b++)if(pairKProfiles(V[i][a],V[j][b],2047^m)){r[a]|=1<<b;ok=true;}
 if(ok)table[i][j].set(m,r);}
 return{M,V,table};
}
function kProfileDomain(L,T,first,second,limit=1e5,settingRange=[0,400]){
 const seq=[],v=[0],mask=a=>{let r=0;for(const j of a){const k=1<<j;if(k&r)return 0;r|=k;}return r;},diff=(a,b)=>mask(a.map((z,i)=>(b[i]-z+11)%11)),rest=[0,1,2,3,4,5].filter(i=>i!==first&&i!==second);
 function rec(){if(v.length===T.length){seq.push({v:v.slice(),m:mask(v),n:diff(T,v)});return;}for(let j=1;j<11;j++)if(!v.includes(j)){v.push(j);rec();v.pop();}}rec();
 const lookup=L.table[first][second].get(mask(T)),solutions=[],stats={settings:0,nodes:0,trunc:0};if(!lookup)return {stats,solutions};
 for(let a=0;a<20;a++)for(let b=0;b<20;b++)if(lookup[a]>>b&1&&20*a+b>=settingRange[0]&&20*a+b<settingRange[1]){stats.settings++;
 const choices=rest.map(j=>{let out=[];for(const x of seq)if(x.n){const p=L.table[first][j].get(x.m),q=L.table[second][j].get(x.n);if(!p||!q)continue;for(let t=p[a]&q[b];t;t&=t-1)out.push({v:x.v,l:j,p:31-Math.clz32(t&-t)});}return out;}).sort((p,q)=>p.length-q.length);
 const placed=[{l:first,p:a,v:Array(T.length).fill(0)},{l:second,p:b,v:T}];
 function join(queue){stats.nodes++;if(!queue.length){solutions.push(placed.map(x=>({...x})));return;}for(const x of queue[0]){const next=queue.slice(1).map(pool=>pool.filter(y=>{const z=L.table[x.l][y.l].get(diff(x.v,y.v));return z&&(z[x.p]>>y.p&1);}));if(next.some(q=>!q.length))continue;placed.push(x);join(next);placed.pop();if(solutions.length>=limit){stats.trunc=1;return;}}}
 join(choices);if(stats.trunc)return{stats,solutions};}
 return{stats,solutions};
}
function alignC11(L,placed){
 const M=L.M,V=L.V,by=Array(6);for(const p of placed)by[p.l]=p;
 const n=M.length*6,D=[];for(let i=0;i<6;i++)for(let j=i+1;j<6;j++){
 let forbid=0;for(let k=0;k<by[i].v.length;k++)forbid|=1<<((by[j].v[k]-by[i].v[k]+11)%11);
 const ok=pairKProfiles(V[i][by[i].p],V[j][by[j].p],2047^forbid,true);if(!ok.length)return null;D.push({i,j,ok});}D.sort((x,y)=>x.ok.length-y.ok.length);
 function root(parent,step,x){let a=x,v=0;while(a!==parent[a]){v+=step[a];a=parent[a];}return[a,v%11];}
 function dfs(k,parent,step){
 if(k===D.length){const rows=Array.from({length:by[0].v.length},(_,m)=>by.map((p,j)=>11*j+p.v[m]));for(let r=0;r<M.length;r++){const q=[];for(let i=0;i<6;i++){const [u,s]=root(parent,step,6*r+i);for(const x of V[i][by[i].p][r])q.push(11*i+(x+s)%11);}rows.push(q);}return rows;}
 const {i,j,ok}=D[k];for(const sol of ok){const p=parent.slice(),s=step.slice();let valid=true;for(const [r,v]of sol){const [x,a]=root(p,s,6*r+i),[y,b]=root(p,s,6*r+j);if(x===y){if((b-a-v+22)%11){valid=false;break;}}else{p[y]=x;s[y]=(v+a-b+22)%11;}}if(valid){const hit=dfs(k+1,p,s);if(hit)return hit;}}return null;}
 return dfs(0,Array.from({length:n},(_,i)=>i),Array(n).fill(0));
}
function coverC11Profiles(L,placed,P){
 const M=L.M,n=M.length,By=Array(6);for(const item of placed)By[item.l]=item;
 const base=Array.from({length:By[0].v.length},(_,t)=>By.map((c,l)=>11*l+c.v[t]));
 function bits(q){let m=0n;for(let i=0;i<q.length;i++)for(let j=0;j<i;j++){let z=1n<<BigInt(P.pid[q[i]][q[j]]);if(m&z)return null;m|=z;}return m;}
 let pre=0n;for(let q of base){let m=bits(q);if(m===null||m&pre)throw Error('bad transversal');pre|=m;}
 const pools=[];for(let r=0;r<n;r++){const cells=Array.from({length:6},(_,i)=>({i,v:L.V[i][By[i].p][r]})).filter(c=>c.v.length);cells.sort((a,b)=>b.v.length-a.v.length||a.i-b.i);const pool=[];
 function put(k,q){if(k===cells.length){let m=bits(q);if(m!==null&&!(m&pre))pool.push({q:q.slice(),m});return;}const {i,v}=cells[k];for(let shift=0;shift<(k===0?1:11);shift++){const t=v.map(x=>11*i+(x+shift)%11),next=q.concat(t),m=bits(next);if(m!==null&&!(m&pre))put(k+1,next);}}
 put(0,[]);if(!pool.length)return null;pools.push(pool);}
 const chosen=base.slice();function dfs(d,mask){if(!d.length)return chosen.slice();let best=null,index;for(let i=0;i<d.length;i++){const q=d[i].filter(v=>!(v.m&mask));if(!q.length)return null;if(!best||q.length<best.length){best=q;index=i;}}
 const rest=d.slice(0,index).concat(d.slice(index+1));for(const v of best){chosen.push(v.q);const hit=dfs(rest,mask|v.m);chosen.pop();if(hit)return hit;}return null;}return dfs(pools,pre);
}
function verifyDirectionTable(base){if(base.length!==13)throw Error('13 blocks');const pairs=new Set;for(const q of base)for(let a=0;a<11;a++){const row=q.map(x=>11*Math.floor(x/11)+(x%11+a)%11);if(new Set(row).size!==6)throw Error('block');for(let i=0;i<6;i++)for(let j=0;j<i;j++){const k=[row[i],row[j]].sort((a,b)=>a-b).join(',');if(pairs.has(k))throw Error('repeated '+k);pairs.add(k);}}if(pairs.size!==2145)throw Error('missing');return true;}
export {pairKProfiles,c11matrices,canonOrbitMatrix,fastMatrices,affineSets,buildFiveAllowed,unrestrictedFive,fiveDomainCheck,buildKAllowed,kProfileDomain,alignC11,coverC11Profiles,verifyDirectionTable};
