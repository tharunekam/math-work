const {rationalPlace}=require("./ternary-third-five.cjs");
const {replacementProfiles,allowedF9,f9Joint}=require("./ternary-six-transversals.cjs");
function constrainedProfiles(row,word,profile,K){
 const F=rationalPlace(row.f),{read,zero,prod,quotient,addV:add,subV:sub,scale,key}=F;
 const old=row.lengths.map(read),h=old.length,n=profile.rows.length,z=zero(),eq=(a,b)=>key(a)===key(b);
 const w=Array.from({length:n},()=>Array(n).fill(z));let t=0;for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)w[i][j]=w[j][i]=old[word[t++]];
 let u,v,B,C,M,det=z;outer:for(u=1;u<n;u++)for(v=u+1;v<n;v++){B=w[0][u];C=w[0][v];M=sub(add(B,C),w[u][v]);det=sub(scale(prod(B,C),4),prod(M,M));if(!eq(det,z))break outer}if(eq(det,z))throw Error("collinear core");
 const sites=w[0].map((d,i)=>({d,l:sub(add(B,d),w[u][i]),m:sub(add(C,d),w[v][i])}));
 const successful=[],indeterminate=[];
 for(const rr of profile.rows)for(const vec of rr.alternatives){
   const ids=Array.from({length:n},(_,i)=>i).filter(i=>i!==rr.id),labels=[...vec].map(Number),rels=[];
   for(let i=0;i<ids.length;i++)for(let j=0;j<i;j++){const m=labels[i],k=labels[j];if(m!==k&&(m>=h||k>=h))continue;
    const a=sites[ids[i]],b=sites[ids[j]],dq=m===k?z:sub(old[m],old[k]);
    rels.push({l:sub(a.l,b.l),m:sub(a.m,b.m),rhs:sub(sub(a.d,b.d),dq)});
   }
   let X,Y;
   outer2:for(let i=0;i<rels.length;i++)for(let j=0;j<i;j++){let r=rels[i],s=rels[j],d=sub(prod(r.l,s.m),prod(r.m,s.l));if(eq(d,z))continue;
    X=quotient(sub(prod(r.rhs,s.m),prod(r.m,s.rhs)),d);Y=quotient(sub(prod(r.l,s.rhs),prod(r.rhs,s.l)),d);break outer2;
   }
   if(!X){indeterminate.push({idx:rr.id,vec});continue}
   const radius=add(add(prod(B,prod(X,X)),prod(M,prod(X,Y))),prod(C,prod(Y,Y)));
   const ds=sites.map(t=>sub(add(radius,t.d),add(prod(X,t.l),prod(Y,t.m))));
   if(ds.some(q=>eq(q,z)))continue;
   let vals=old.map(key),ok=true;
   for(let i=0;i<ids.length;i++){const q=key(ds[ids[i]]),k=labels[i];if(vals[k]&&vals[k]!==q||!vals[k]&&vals.includes(q)){ok=false;break}vals[k]=q}
   if(!ok||old.some(q=>F.integralAt(quotient(q,ds[rr.id]),3)))continue;
   successful.push({idx:rr.id,vec,ds:ds.map(key),vals});
 }
 return {id:profile.id,successful,indeterminate,capacity:n+profile.rows.reduce((s,r)=>s+Math.min(3,[...successful,...indeterminate].filter(t=>t.idx===r.id).length),0)};
}
function varyingTiles(row,word,data){
 const F=rationalPlace(row.f),{read,zero,prod,quotient,addV:add,subV:sub,scale,key}=F;
 const old=row.lengths.map(read),keys=new Set(old.map(key)),zeroKey=key(zero()),fromKey=s=>read(row.f?s.split(':'):s);
 const n=8,w=Array.from({length:n},()=>Array(n).fill(zero()));let t=0;
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)w[i][j]=w[j][i]=old[word[t++]];
 let b,c,B,C,M,det=zero();outer:for(b=1;b<n;b++)for(c=b+1;c<n;c++){
   B=w[0][b];C=w[0][c];M=sub(add(B,C),w[b][c]);det=sub(scale(prod(B,C),4),prod(M,M));if(key(det)!==zeroKey)break outer}
 if(key(det)===zeroKey)throw Error('degenerate');
 const P=data.positions.map(s=>{
   const ds=s.distances.map(fromKey),d=ds[0],l=sub(add(B,d),ds[b]),m=sub(add(C,d),ds[c]);
   const x=quotient(sub(scale(prod(C,l),2),prod(M,m)),det),y=quotient(sub(scale(prod(B,m),2),prod(M,l)),det);
   return {...s,d,l,m,x,y};
 });
 const distances=P.map((u,i)=>P.map((v,j)=>key(sub(add(u.d,v.d),add(prod(u.x,v.l),prod(u.y,v.m))))));
 const params=new Map();for(const u of P)if(u.inner){let q=fromKey(u.inner);params.set(key(q),q);q=scale(q,1,3);params.set(key(q),q)}
 let rich=0,maxSites=8,maxSurplus=-999;
 for(const d of params.values()){
   const inner=new Set([key(d),key(scale(d,3))]);if([...inner].some(x=>keys.has(x)))continue;
   const ids=P.map((_,i)=>i).filter(i=>!P[i].inner||inner.has(P[i].inner));
   const sizes=[1,1,1,1,1,1,1,1,0];
   function scan(rest,used,count,I,external){
   maxSites=Math.max(maxSites,count);
   const surplus=count*(count-1)/2-I-6*count;maxSurplus=Math.max(maxSurplus,surplus);if(surplus>0)rich++;
   for(let j=0;j<rest.length;j++){
    const a=rest[j],k=P[a].kid,s=sizes[k];if(s>=4)continue;
    const ext=new Set(external);let allowed=true;
    for(let i=0;i<n;i++)if(i!==k){let d=P[a].distances[i];if(inner.has(d)){allowed=false;break}ext.add(d)}
    if(!allowed)continue;
    for(const b of used){const d=distances[a][b];if(P[b].kid===k){if(!inner.has(d)){allowed=false;break}}else{if(inner.has(d)){allowed=false;break}ext.add(d)}}
    if(!allowed||ext.size>6)continue;
    sizes[k]++;scan(rest.slice(j+1),[...used,a],count+1,I+s,ext);sizes[k]--;
   }
  }
  scan(ids,[],8,0,keys);
 }
 return {id:data.id,solution:data.sol,parameters:params.size,maxSites,maxSurplus,rich};
}
function eightClose(patterns,solutions,first){
 const words=patterns.patterns,K=6,n=8;
 function budget(r){
  const caps=r.rows.map(v=>Math.min(4,1+v.alternatives.length));
  let max=-100;function scan(i,s,e){if(i===n){max=Math.max(max,e-6*s);return}
   for(let m=1;m<=caps[i];m++)scan(i+1,s+m,e+s*m);}
  scan(0,0,0);return max;
 }
 function stabilize(start){
   let ids=start,records=[],q;
   while(true){q=replacementProfiles(words,n,K,ids);
    const keep=q.filter(r=>budget(r)>0).map(r=>r.id);records.push({from:ids.length,keep});
    if(keep.length===ids.length||keep.length===0)return {ids:keep,records,q};
    ids=keep;
   }
 }
 const base=stabilize(first.remaining);
 const finite=[];
 for(const p of base.q){const table=solutions.by_pattern[p.id];if(table.flexible)continue;
  for(const [sol,row] of table.solutions.entries()){
   const ratio=allowedF9(row);if(ratio.flat().some(t=>!t.length)||!f9Joint(words[p.id],n,ratio))continue;
   const matches=constrainedProfiles(row,words[p.id],p,K);
   if(matches.indeterminate.length)throw Error("unresolved linear system");
   const summary={id:p.id,sol,capacity:matches.capacity,positions:matches.successful.length};
   if(matches.capacity>=14){
    const positions=[...new Map(matches.successful.map(s=>[s.ds.join(";"),{kid:s.idx,distances:s.ds,inner:s.ds[s.idx]}])).values()];
    const search=varyingTiles(row,words[p.id],{id:p.id,sol,positions});
    if(search.rich!==0)throw Error("rich variable-palette tile");
    summary.search=search;
   }
   finite.push(summary);
  }
 }
 const last=stabilize(base.ids.filter(i=>solutions.by_pattern[i].flexible));
 const common=[];
 for(const r of last.q){if(r.rows.some(s=>s.alternatives.length!==1))throw Error("unexpected replacement multiplicity");
  const vector=[];
  for(let i=0;i<n;i++){const cols=new Set();
   for(let j=0;j<n;j++)if(i!==j)cols.add(r.rows[j].alternatives[0][i-(j<i?1:0)]);
   if(cols.size!==1)throw Error("inconsistent broadcast");
   vector.push([...cols][0]);
  }
  common.push({id:r.id,vector:vector.join("")});
 }
 if(base.ids.length!==16||finite.length!==11||last.ids.join(",")!=="368,398,858,1081"||common.length!==4)throw Error("unexpected final sizes");
 return {initial:base.records,rigid:finite,flex:last.records,common};
}
if(require.main===module){
 const fs=require("node:fs"),read=p=>JSON.parse(fs.readFileSync(p,"utf8"));
 const [a,b,c]=process.argv.slice(2);
 process.stdout.write(JSON.stringify(eightClose(read(a),read(b),read(c)),null,2)+"\n");
}
