function verify() {
  const mod=x=>((x%3)+3)%3;
  const zero=n=>Array(n).fill(0);
  const add=(a,b,k=1)=>a.map((x,i)=>mod(x+k*b[i]));
  const scale=(a,k)=>a.map(x=>mod(x*k));
  const dot=(a,b)=>mod(a.reduce((s,x,i)=>s+x*b[i]*(i===13?-1:1),0));
  const unit=(n,j)=>zero(n).map((_,i)=>+(i===j));
  const pow=n=>3**n;
  const digits=(a,n)=>Array.from({length:n},(_,i)=>Math.floor(a/pow(i))%3);
  const linear=(B,c)=>B.reduce((v,b,i)=>c[i]?add(v,b,c[i]):v,zero(14));
  function elim(A,n) {
    A=A.map(a=>a.slice());const piv=[];
    for(let j=0,r=0;j<n;j++){
      let k=r;while(k<A.length&&!A[k][j])k++;if(k===A.length)continue;
      [A[k],A[r]]=[A[r],A[k]];A[r]=scale(A[r],A[r][j]);
      for(let i=0;i<A.length;i++)if(i!==r&&A[i][j])A[i]=add(A[i],A[r],-A[i][j]);
      piv.push(j);r++;
    }
    return [A.slice(0,piv.length),piv];
  }
  function kernel(A,n) {
    const [E,p]=elim(A,n),N=[];
    for(let j=0;j<n;j++)if(!p.includes(j)){const v=unit(n,j);p.forEach((k,i)=>v[k]=mod(-E[i][j]));N.push(v);}
    return N;
  }
  const orth=(B,S)=>kernel(S.map(s=>B.map(b=>dot(s,b))),B.length).map(c=>linear(B,c));
  function assert(x,m="invariant"){if(!x)throw Error(m);}
  function split(B,u){
    let v=B.find(b=>dot(b,u));assert(v&&dot(u,u)===0);
    v=scale(v,dot(u,v));v=add(v,u,-2*dot(v,v));
    assert(dot(u,v)===1&&dot(v,v)===0);
    return [v,orth(B,[u,v])];
  }
  const pairs=[[[0,1],[2,3]],[[0,2],[1,3]],[[0,3],[1,2]]];
  function roster(state){
    const H=[],D=[];let l=4;
    state.forEach((s,g)=>{
      const [a,b]=pairs[g];
      if(s===0){H.push([...a,l,l+1],[...b,l,l+2]);}
      else if(s===1){H.push([...a,l,l+1],[...b,l+2,-1]);}
      else {H.push([...a,l+2,-1],[...b,l,l+1]);}
      l+=3;
    });
    H.filter(h=>!h.includes(-1)).forEach(h=>D.push(zero(14).map((_,j)=>+h.includes(j))));
    assert(D.every(u=>D.every(v=>dot(u,v)===1)));
    return [H,D];
  }
  function frame(D){
    const W=D.slice(1).map(d=>add(d,D[0],-1));assert(elim(W,14)[1].length===W.length);
    let B=orth(Array.from({length:14},(_,i)=>unit(14,i)),[D[0]]);
    const todo=W.map(w=>w.slice());
    while(todo.length){const u=todo.shift(),[v,C]=split(B,u);B=C;for(let j=0;j<todo.length;j++)todo[j]=add(todo[j],u,-dot(todo[j],v));}
    const P=[];
    while(B.length>1){
      let u=null;for(let t=pow(B.length)-1;t>0;t--){let w=linear(B,digits(t,B.length));if(!dot(w,w)){u=w;break;}}
      assert(u);const [v,C]=split(B,u);P.push([u,v]);B=C;
    }
    assert(B.length===1&&dot(B[0],B[0]));
    return [W,P,B[0]];
  }
  // Independent line-splitting recursion. For a fixed hyperbolic pair e,f, every
  // maximal isotropic space contains e or meets e-perp in the graph of a
  // linear functional on a maximal isotropic space of the smaller form.
  function *isotropic(P,z){
    if(!P.length){yield [];return;}
    const [[e,f],...tail]=P, B0=[...tail.flat(),z];
    for(const B of isotropic(tail,z)){
      yield [e,...B];
      const k=B.length,n=B0.length, G=B.map(b=>B0.map(c=>dot(b,c)));
      const [A,p]=elim(G.map((g,i)=>[...g,...unit(k,i)]),n);
      assert(p.length===k);
      const dual=Array.from({length:k},(_,j)=>{const c=zero(n);p.forEach((v,i)=>c[v]=A[i][n+j]);return linear(B0,c);});
      assert(B.every((b,i)=>dual.every((d,j)=>dot(b,d)===+(i===j))));
      const h=kernel(G,n).map(c=>linear(B0,c)).find(v=>dot(v,v));assert(h);
      for(let a=0;a<pow(k);a++){
        const l=digits(a,k),R=B.map((b,i)=>add(b,e,l[i]));
        const u0=linear(dual,l.map(x=>mod(-x)));
        for(let t=0;t<3;t++){
          const u=add(u0,h,t),v=add(add(f,u),e,-2*dot(u,u));
          yield [...R,v];
        }
      }
    }
  }
  // Physical points in six coordinates; no bitset representation.
  const V=Array.from({length:729},(_,i)=>digits(i,6)), enc=v=>v.reduce((s,x,i)=>s+x*pow(i),0);
  const neg=V.map(v=>enc(scale(v,2))),norm=neg.map((n,i)=>Math.min(i,n));
  const tab=new Uint16Array(729*729);
  for(let i=0;i<729;i++)for(let j=0;j<729;j++)tab[i*729+j]=enc(add(V[i],V[j]));
  const ap=(a,b)=>tab[a*729+b];
  const projective=Array.from({length:728},(_,i)=>i+1).filter(i=>norm[i]===i);
  const ep=(a,b)=>[norm[ap(a,b)],norm[ap(a,neg[b])]];
  const span=(a,b,c)=>{const R=new Set();for(const x of [0,a,neg[a]])for(const y of [0,b,neg[b]])for(const z of [0,c,neg[c]]){const v=norm[ap(ap(x,y),z)];if(v)R.add(v);}return R;};
  const capadd=(R,x)=>x&&!R.has(x)&&Array.from(R).every(y=>ep(x,y).every(z=>!R.has(z)));
  const addpair=(used,a,b)=>{const q=ep(a,b);if(!q[0]||!q[1]||q[0]===q[1]||q.some(z=>used.has(z)))return false;q.forEach(z=>used.add(z));return true;};
  function check(H,C,count){
    count.all++;
    const x=Array.from({length:14},(_,j)=>norm[enc(C.map(r=>mod(r[j]*(j===13?-1:1))))]);
    const S=new Set(x);if(S.size!==14||S.has(0))return;
    for(let i=0;i<14;i++)for(let j=i+1;j<14;j++)if(ep(x[i],x[j]).some(z=>S.has(z)))return;
    count.cap++;
    const P=H.map(h=>span(...h.slice(0,3).map(i=>x[i]))), M=H.map(h=>new Set(h.filter(i=>i>=0).map(i=>x[i])));
    for(let i=0;i<6;i++){
      assert(P[i].size===13);
      for(const z of S)if(P[i].has(z)!==M[i].has(z))return;
      for(let j=0;j<i;j++)for(const z of P[i])if(P[j].has(z)!==(M[i].has(z)&&M[j].has(z)))return;
    }
    count.host++;
    const occ=new Set(P.flatMap(p=>Array.from(p)));
    function secants(R){
      const used=new Set(occ),list=Array.from(R);
      for(let a=0;a<4;a++)for(const b of list){
        if(x[a]===b||x.slice(0,a).includes(b))continue;
        if(P.some(p=>p.has(x[a])&&p.has(b)))continue;
        if(!addpair(used,x[a],b))return null;
      }
      return used;
    }
    if(!secants(S))return;count.secant++;
    const choices=H.filter(h=>h[3]<0).map(h=>{const [a,b,c]=h.slice(0,3).map(i=>x[i]);return [1,2].flatMap(u=>[1,2].map(v=>norm[ap(ap(a,u===1?b:neg[b]),v===1?c:neg[c])]));});
    function outside(R,T,a,b,used,Aextra,Bextra) {
  const marks=new Set([...R,a,b]), forbidden=new Set([...used,...Aextra,...Bextra,...ep(a,b),...marks]);
  const pairs=[];
  const insert=(u,v)=>{if(u>v)[u,v]=[v,u]; if(!pairs.some(p=>p[0]===u&&p[1]===v))pairs.push([u,v]);};
  for(const u of x.slice(0,4))for(const v of marks)if(u!==v&&!P.some(p=>p.has(u)&&p.has(v)))insert(u,v);
  const ts=[...T,a,b];for(let i=0;i<5;i++)for(let j=0;j<i;j++)insert(ts[i],ts[j]);
  insert(a,x[13]);insert(b,x[13]);assert(pairs.length===48);
  const centers=[...x.slice(0,4),a,b], lists=centers.map(c=>pairs.map((p,i)=>p.includes(c)?i:-1).filter(i=>i>=0));assert(lists.every(l=>l.length===9));
  const domain=new Set(projective.filter(q=>!forbidden.has(q)));
  const edges=pairs.map(([u,v])=>{
    const line=new Set([u,v,...ep(u,v)]), seen=new Set(line), E=[];
    const uv=[0,u,neg[u]], vv=[0,v,neg[v]];
    for(const q of domain)if(!seen.has(q)){
      const grid=uv.map(s=>vv.map(t=>norm[ap(ap(q,s),t)]));
      for(const z of grid.flat())seen.add(z);
      if(grid.flat().some(z=>marks.has(z)))continue;
      for(let i=0;i<3;i++)for(let j=0;j<3;j++)if(domain.has(grid[i][j]))
        for(let k=i+1;k<3;k++)for(let l=0;l<3;l++)if(l!==j&&domain.has(grid[k][l]))E.push([grid[i][j],grid[k][l]]);
    }
    return E;
  });
  const before=domain.size; let rounds=0;
  const bit=new Map([...marks].map((q,i)=>[q,1<<i])), masks=pairs.map(([u,v])=>bit.get(u)|bit.get(v));
  const centerMask=centers.reduce((s,q)=>s|bit.get(q),0);
  function cover(available,used=0){
    const rem=centerMask&~used;if(!rem)return true;
    let opts=null;
    for(let c=0;c<6;c++)if(rem&bit.get(centers[c])){
      const list=lists[c].filter(i=>available[i]&&!(used&masks[i]));
      if(!opts||list.length<opts.length)opts=list;
    }
    return opts.some(i=>cover(available,used|masks[i]));
  }
  for(;;){
    rounds++;
    if(edges.some(e=>!e.length))return [before,domain.size,0,rounds];
    const sets=edges.map(e=>new Set(e.flat()));
    let changed=false;
    for(const q of domain)if(!cover(sets.map(s=>s.has(q)))){domain.delete(q);changed=true;}
    if(domain.size<18)return [before,domain.size,0,rounds];
    if(!changed)return [before,domain.size,1,rounds];
    for(let i=0;i<edges.length;i++)edges[i]=edges[i].filter(([a,b])=>domain.has(a)&&domain.has(b));
  }
}
let mixed=false,full=false;
    function extend(R,T){
      
      if(T.length!==choices.length){for(const z of choices[T.length])if(capadd(R,z))extend(new Set([...R,z]),[...T,z]);return;}
      const used=secants(R);if(!used)return;mixed=true;if(T.length!==3)return;
      for(let i=0;i<3;i++)for(let j=i+1;j<3;j++)if(!addpair(used,T[i],T[j]))return;
      const extra=[];
      for(const q of projective)if(!used.has(q)&&capadd(R,q)){
        const E=new Set();if([...x.slice(0,4),...T,x[13]].every(b=>addpair(E,q,b))&&Array.from(E).every(e=>!used.has(e)))extra.push([q,E]);
      }
      for(let i=0;i<extra.length;i++)for(let j=0;j<i;j++){
        const [a,A]=extra[i],[b,B]=extra[j];
        if(A.has(b)||B.has(a)||Array.from(A).some(z=>B.has(z)))continue;
        if(ep(a,b).every(z=>!R.has(z)&&!used.has(z)&&!A.has(z)&&!B.has(z))){full=true; count.extensions=(count.extensions||0)+1;const out=outside(R,T,a,b,used,A,B);count.hist??={};const key=out.join(',');count.hist[key]=(count.hist[key]||0)+1;}
      }
    }
    extend(S,[]);if(mixed)count.mixed++;if(full)count.full19++;
  }
  const rows=[];
  // Check every pattern, not only its permutation orbit.
  for(let a=1;a<=1;a++)for(let b=1;b<=1;b++)for(let c=1;c<=1;c++){
    const state=[a,b,c],[H,D]=roster(state),[W,P,z]=frame(D),count={pattern:state.join(""),all:0,cap:0,host:0,secant:0,mixed:0,full19:0};
    for(const B of isotropic(P,z)){
      const C=[...W,...B];assert(C.length===6);
      if(count.all%1024===0){assert(elim(C,14)[1].length===6);assert(C.every(u=>C.every(v=>dot(u,v)===0)&&dot(u,D[0])===0));}
      check(H,C,count);
    }
    assert(count.all===P.reduce((n,_,i)=>n*(pow(i+1)+1),1));
    const s=state.filter(x=>x===0).length,star=s===0&&[0,1,2,3].some(q=>H.filter(h=>h[3]>=0).every(h=>h.slice(0,2).includes(q)));
    const expected=s?0:star?10368:3072;
    assert(count.cap===expected&&count.host===(star?2560:0)&&count.secant===(star?1792:0)&&count.mixed===(star?1792:0)&&count.full19===(star?768:0),JSON.stringify(count));
    rows.push(count);
  }
  return rows;
}
console.log(JSON.stringify(verify(),null,2));
