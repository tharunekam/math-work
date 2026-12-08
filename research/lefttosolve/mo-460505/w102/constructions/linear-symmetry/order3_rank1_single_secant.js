function verifyRankOneSingle() {
  const n=432,W=14,D=Array.from({length:27},(_,x)=>[x%3,Math.floor(x/3)%3,Math.floor(x/9)%3]);
  const enc=a=>a[0]+3*a[1]+9*a[2], add=(a,b)=>enc(D[a].map((x,i)=>(x+D[b][i])%3)), neg=a=>enc(D[a].map(x=>(3-x)%3)), norm=a=>D[a].find(x=>x!==0)===2?neg(a):a;
  const q=[13,22,7,25].map(norm),h0=1;
  const h0secants=q.reduce((s,a,i)=>s+q.slice(i+1).filter(b=>[norm(add(a,b)),norm(add(a,neg(b)))].includes(h0)).length,0);
  if(h0secants!==1)throw Error("wrong quadrangle");
  // Direct physical orbit at p=(px,py), with label (f,wx,wy).
  const physical=(l,a,p)=>[ (D[l][0]+3-a*a%3)%3, (D[l][1]+a*(p%3))%3, (D[l][2]+a*Math.floor(p/3))%3, a, p%3, Math.floor(p/3) ];
  const thirdLabel=(x,y,p)=>{const v=x.map((z,i)=>(6-z-y[i])%3),a=v[3];if(v[4]!==p%3||v[5]!==Math.floor(p/3))throw Error("bad p");return enc([(v[0]+a*a)%3,(v[1]+6-a*(p%3))%3,(v[2]+6-a*Math.floor(p/3))%3]);};
  const banLocal=Array.from({length:27},()=>new Uint32Array(27));
  for(let x=0;x<27;x++)for(let y=0;y<27;y++)for(let a=0;a<3;a++)for(let b=0;b<3;b++){if(x===y&&a===b)continue;banLocal[x][y]|=1<<thirdLabel(physical(x,a,0),physical(y,b,0),0);}
  const masks=[],sets=[];
  // Independent local domain: directly test all 4-subsets against every physical pair.
  for(let a=0;a<27;a++)for(let b=a+1;b<27;b++)for(let c=b+1;c<27;c++)for(let d=c+1;d<27;d++){
    const s=[a,b,c,d],m=s.reduce((v,x)=>v|(1<<x),0);let ok=true;
    for(let i=0;i<4;i++)for(let j=i;j<4;j++){if(banLocal[s[i]][s[j]]&m)ok=false;if(i!==j&&q.includes(norm(add(s[i],neg(s[j])))))ok=false;}
    if(ok){sets.push(s);masks.push(m);}
  }
  if(sets.length!==432)throw Error("domain "+sets.length);
  const ds=[1,3,4,7], C=[], rel=[];
  for(const p of ds){
    const p2=(3-p%3)%3+3*((3-Math.floor(p/3))%3),bad=Array.from({length:27},()=>new Uint32Array(27));
    for(let x=0;x<27;x++)for(let y=0;y<27;y++)for(let a=0;a<3;a++)for(let b=0;b<3;b++)bad[x][y]|=1<<thirdLabel(physical(x,a,0),physical(y,b,p),p2);
    const arr=new Uint32Array(n*n*W);let count=0;
    for(let i=0;i<n;i++)for(let j=0;j<n;j++){let bm=0;for(const x of sets[i])for(const y of sets[j])bm|=bad[x][y];const off=(i*n+j)*W;for(let k=0;k<n;k++)if(!(bm&masks[k])){arr[off+(k>>5)]|=1<<(k&31);count++;}}
    C.push(arr);rel.push(count);
  }
  const lines=[];for(let i=0;i<9;i++)for(let j=i+1;j<9;j++)for(let k=j+1;k<9;k++)if(add(add(3*i,3*j),3*k)===0){const dir=norm(add(3*j,neg(3*i)))/3;lines.push([i,j,k,ds.indexOf(dir)]);}
  const all=new Uint32Array(W).fill(0xffffffff);all[W-1]=0xffff;
  const anchors=new Uint32Array(W);for(let i=0;i<n;i++)if(masks[i]&1)anchors[i>>5]|=1<<(i&31);
  const ids=a=>{const s=[];for(let w=0;w<W;w++){let v=a[w];while(v){const z=v&-v;s.push(32*w+31-Math.clz32(z));v=(v^z)>>>0;}}return s;};
  const single=i=>{const a=new Uint32Array(W);a[i>>5]=1<<(i&31);return a;};
  const eq=(a,b)=>a.every((x,i)=>x===b[i]);
  function prop(dom){
    let change=true;
    while(change){change=false;
      const lists=dom.map(ids);
      if(lists.some(x=>!x.length))return false;
      for(const [i,j,k,h] of lines){
        const vs=[i,j,k].sort((a,b)=>lists[a].length-lists[b].length);
        if(lists[vs[0]].length!==1)continue;
        const a=lists[vs[0]][0],B=vs[1],Z=vs[2],s1=new Uint32Array(W),s2=new Uint32Array(W),table=C[h];
        for(const b of ids(dom[B])){
          const off=(a*n+b)*W;let yes=false;for(let w=0;w<W;w++){const v=table[off+w]&dom[Z][w];if(v){yes=true;s2[w]|=v;}}
          if(yes)s1[b>>5]|=1<<(b&31);
        }
        if(!s1.some(x=>x)||!s2.some(x=>x))return false;
        if(!eq(s1,dom[B])){dom[B]=s1;change=true;lists[B]=ids(s1);}
        if(!eq(s2,dom[Z])){dom[Z]=s2;change=true;lists[Z]=ids(s2);}
      }
    }
    return true;
  }
  const stats=[0,0,0,0],passed=[0,0,0,0],domain=Array.from({length:9},(_,i)=>[0,1,3].includes(i)?anchors.slice():all.slice()),A=[0,1,3];
  let surviving=0;
  function dfs(dom,dep){stats[dep]++;if(!prop(dom))return;passed[dep]++;if(dep===3){surviving++;return;}const p=A[dep];for(const a of ids(dom[p])){const d=dom.slice();d[p]=single(a);dfs(d,dep+1);}}
  dfs(domain,0);
  if(surviving)throw Error("surviving anchor assignments "+surviving);
  return {h0secants,quadrangle:q,localDomain:n,anchorDomain:ids(anchors).length,allowedOrderedTriples:rel,stats,passed,surviving,lines};
}
console.log(JSON.stringify(verifyRankOneSingle()));
