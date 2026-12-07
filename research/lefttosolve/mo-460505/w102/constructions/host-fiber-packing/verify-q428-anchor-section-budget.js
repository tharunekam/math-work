// Additional contained-host and exterior-budget census, based on 2e052a0d1a57f82015784919233791a2bbd6c8f2
// Derived from independently replayed pinned verifier 1a5d47ad06591e0ea7e2efec0a49e147a641e7e6 (blob 1306f6a65b0308e3b97495dbaf74f8d0f96032f7). New anchor-inside-support filter; single representative star roster.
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

    // Independent quotient calculation: representatives with a fixed pivot zero.
    function quotientOK(p,R){
      const j=V[p].findIndex(a=>a), inv=V[p][j];
      const proj=q=>{const k=mod(-V[q][j]*inv);return norm[k===0?q:ap(q,k===1?p:neg[p])];};
      const Y=Array.from(R,proj),Z=new Set(Y);
      if(Z.has(0)||Z.size!==R.size)return false;
      for(let i=0;i<4;i++)for(let k=0;k<Y.length;k++)if(Y[k]!==Y[i]&&ep(Y[i],Y[k]).some(z=>Z.has(z)))return false;
      return true;
    }
    const forb=new Set();
    for(let i=0;i<4;i++)for(let j=0;j<14;j++)for(let k=j+1;k<14;k++)if(i!==j&&i!==k)
       for(const q of span(x[i],x[j],x[k]))forb.add(q);
    const anchors=projective.filter(q=>!forb.has(q));
    for(const p of projective)assert(quotientOK(p,S)===!forb.has(p),"independent initial quotient test");
    count.anchorCodes=(count.anchorCodes||0)+(anchors.length>0);
    count.anchorPairs=(count.anchorPairs||0)+anchors.length;
    count.anchorHistogram=count.anchorHistogram||{};
    count.anchorHistogram[anchors.length]=(count.anchorHistogram[anchors.length]||0)+1;
    let codeOK=false;
    const choices=H.filter(h=>h[3]<0).map(h=>{const [a,b,c]=h.slice(0,3).map(i=>x[i]);return [1,2].flatMap(u=>[1,2].map(v=>norm[ap(ap(a,u===1?b:neg[b]),v===1?c:neg[c])]));});
    function rec(R,T,alive){
      if(T.length===3){
        const used=secants(R);if(!used)return;
        count.mixedRosters=(count.mixedRosters||0)+1;
        count.anchorMixedRosters=(count.anchorMixedRosters||0)+(alive.length>0);
        count.anchorMixedPairs=(count.anchorMixedPairs||0)+alive.length;
        for(const p of anchors)assert(quotientOK(p,R)===alive.includes(p),"independent mixed quotient test");
        if(alive.length)codeOK=true;
        for(const p of alive){
          const extra=[];
          for(const q of projective)if(q!==p&&!used.has(q)&&capadd(R,q)){
            let ok=true;
            for(let i=0;i<4&&ok;i++)for(const b of R)if(b!==x[i]&&span(x[i],b,q).has(p)){ok=false;break;}
            assert(quotientOK(p,new Set([...R,q]))===ok,"independent extra quotient test");
            if(!ok)continue;
            const E=new Set();if(x.slice(0,4).every(a=>addpair(E,a,q))&&Array.from(E).every(e=>!used.has(e)))extra.push([q,E]);
          }
          count.extraHist=count.extraHist||{};
          count.extraHist[extra.length]=(count.extraHist[extra.length]||0)+1;
          assert(extra.length===9);
          const adj=extra.map(([q,E],i)=>extra.map(([r,F],j)=>i!==j&&capadd(new Set([...R,q]),r)&&quotientOK(p,new Set([...R,q,r]))&&!E.has(r)&&!F.has(q)&&Array.from(E).every(v=>!F.has(v))));

          const all=[...R,...extra.map(e=>e[0])], allSet=new Set(all);
          const pivot=V[p].findIndex(a=>a),inv=V[p][pivot];
          const proj=q=>{const k=mod(-V[q][pivot]*inv);return norm[k===0?q:ap(q,k===1?p:neg[p])];};
          // Every additional residual host must be spanned by three of the known or optional marks.
          const cand=new Map();
          for(let i=0;i<all.length;i++)for(let j=i+1;j<all.length;j++)for(let k=j+1;k<all.length;k++){
            const F=span(all[i],all[j],all[k]);
            if(F.size!==13||F.has(p))continue;
            const key=Array.from(F).sort((a,b)=>a-b).join(",");
            if(cand.has(key))continue;
            cand.set(key,null);
            if(P.some(G=>{const I=Array.from(F).filter(q=>G.has(q));return I.length>1||(I.length===1&&!R.has(I[0]));}))continue;
            const M=Array.from(F).filter(q=>allSet.has(q));
            if(M.length<4||M.filter(q=>R.has(q)).length>4)continue;
            cand.set(key,{F,M});
          }
          const possible=Array.from(cand.values()).filter(v=>v!==null);
          let hist=zero(extra.length+1),best=0;

          for(let mask=0;mask<(1<<extra.length);mask++){
            const ids=extra.map((_,i)=>i).filter(i=>(mask>>i)&1);
            if(!ids.every((i,j)=>ids.slice(0,j).every(k=>adj[i][k])))continue;
            // Pairwise clique conditions do not test collinearity of three new marks.
            const Z=new Set(R);let ok=true;
            for(const i of ids){const q=extra[i][0];if(!capadd(Z,q)){ok=false;break;}Z.add(q);}
            if(!ok)continue;
            assert(quotientOK(p,Z));
            hist[ids.length]++;best=Math.max(best,ids.length);
            const t=3+ids.length,a=5+t;
            count.sectionTested=(count.sectionTested||0)+1;
            count.sectionBefore=count.sectionBefore||zero(9);count.sectionBefore[t]++;
            if(t>7)continue;
            const W=secants(Z);assert(W);
            const Zproj=new Set(Array.from(Z,proj));
            const exterior=new Set(Array.from(W).filter(q=>!Z.has(q)).map(proj));
            if(Array.from(exterior).some(q=>Zproj.has(q)))continue;
            count.sectionProj=count.sectionProj||zero(9);count.sectionProj[t]++;
            const a0max=Math.min(a-6,Math.floor((84-exterior.size)/3),Math.floor((108-7*a)/2));
            if(a0max<0)continue;
            count.sectionExterior=count.sectionExterior||zero(9);count.sectionExterior[t]++;
            const mandatory=[];
            for(const A of x.slice(0,4))for(const q of Z){
              if(A===q||x.slice(0,x.indexOf(A)).includes(q)||P.some(G=>G.has(A)&&G.has(q)))continue;
              mandatory.push([A,q,...ep(A,q)]);
            }
            const allowed=[];
            for(const {F,M} of possible){
              const mm=M.filter(q=>Z.has(q));
              if(mm.length!==4)continue;
              const As=mm.filter(q=>x.slice(0,4).includes(q));
              if(As.length>1||mm.some(q=>x.slice(4,13).includes(q))&&As.length!==1)continue;
              if(mandatory.some(([u,v,e,f])=>(F.has(e)||F.has(f))&&!(F.has(u)&&F.has(v))))continue;
              if(Array.from(F).some(q=>!Z.has(q)&&Zproj.has(proj(q))))continue;
              allowed.push({F,M:mm});
            }
            // A point has 3w residual hosts, and each noncontained one consumes >=2 outside positives.
            // Each A already lies on three pair hosts.
            const required=Math.max(0,Math.ceil((t+1)/2)-3);
            const need=Math.max(a-6-a0max,4*required);
            if(allowed.length<need||x.slice(0,4).some(A=>allowed.filter(h=>h.F.has(A)).length<required))continue;
            count.sectionCandidate=count.sectionCandidate||zero(9);count.sectionCandidate[t]++;
            count.allowedHist=count.allowedHist||{};const hkey=t+":"+allowed.length;
            count.allowedHist[hkey]=(count.allowedHist[hkey]||0)+1;

          }
          const key=hist.join(",");
          count.extraCliqueHist=count.extraCliqueHist||{};
          count.extraCliqueHist[key]=(count.extraCliqueHist[key]||0)+1;
          count.maxExtra=Math.max(count.maxExtra||0,best);
        }
        return;
      }
      for(const z of choices[T.length])if(capadd(R,z)){
        const blocked=new Set();
        for(let i=0;i<4;i++)for(const b of R)if(b!==x[i])for(const q of span(x[i],b,z))blocked.add(q);
        rec(new Set([...R,z]),[...T,z],alive.filter(q=>!blocked.has(q)));
      }
    }
    rec(S,[],anchors);
    count.anchorMixedCodes=(count.anchorMixedCodes||0)+codeOK;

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
    assert(count.cap===10368&&count.host===2560&&count.secant===1792);
    rows.push(count);
  }
  return rows;
}
console.log(JSON.stringify(verify(),null,2));
