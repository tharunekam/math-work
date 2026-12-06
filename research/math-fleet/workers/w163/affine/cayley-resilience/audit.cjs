"use strict";
const audit = function audit(){
  let state=1630612;const rnd=n=>{state=(Math.imul(1664525,state)+1013904223)>>>0;return (state>>>8)%n};
  const ok=(b,msg)=>{if(!b)throw Error(msg)};
  let out={directionFamilies:0,directionIncidences:0,profileChecks:0,cleanCosetChecks:0,expectedCountChecks:0,denseBudgetChecks:0,globalBudgetChecks:0,liftTetrahedra:0,squareEntries:0,oddRankCases:0,degreeChecks:0};
  const spaces=(m,d)=>{let ss=new Map([[0n,[0]]]);for(let i=0;i<d;i++){let tt=new Map;for(const H of ss.values()){let set=new Set(H);for(let v=1;v<(1<<m);v++)if(!set.has(v)){let K=H.concat(H.map(x=>x^v)).sort((a,b)=>a-b);let key=K.reduce((z,x)=>z|(1n<<BigInt(x)),0n);tt.set(key,K)}}ss=tt}return [...ss.values()]};
  const choose4=(a,fn)=>{for(let i=0;i<a.length;i++)for(let j=i+1;j<a.length;j++)for(let k=j+1;k<a.length;k++)for(let l=k+1;l<a.length;l++)fn(a[i],a[j],a[k],a[l])};
  for(let m=3;m<=6;m++){
    const N=1<<m;
    for(let d=3;d<=Math.min(4,m);d++){
      let q=1<<d,Hs=spaces(m,d),G=Hs.length;out.directionFamilies++;
      let dirs=Array(N).fill(0);
      for(const H of Hs)for(const x of H)if(x)dirs[x]++;
      for(let x=1;x<N;x++){ok(dirs[x]*(N-1)===G*(q-1),"direction incidence");out.directionIncidences++}
      const cosets=Hs.map(H=>{let seen=new Set(),C=[];for(let s=0;s<N;s++)if(!seen.has(s)){let c=H.map(x=>x^s);c.forEach(x=>seen.add(x));C.push(c)}return C});
      for(let trial=0;trial<36;trial++){
        let R=trial%3===0?0:1, S=Array.from({length:N},()=>R===0||rnd(4)>0), nS=S.filter(Boolean).length;
        let T=Array.from({length:N},()=>Array(N).fill(0)),w=Array(N).fill(0),total=0;
        let budget=trial%4===0?Math.floor(N*(N-1)/(q*(q-1)*2)):trial%4===1?0:trial%4===2?1:Math.floor(N*(N-1)/8);
        let ed=[];for(let x=0;x<N;x++)for(let y=x+1;y<N;y++)if(S[x]&&S[y])ed.push([x,y]);
        for(let i=0;i<Math.min(budget,ed.length);i++){let j=i+rnd(ed.length-i);[ed[i],ed[j]]=[ed[j],ed[i]];let [x,y]=ed[i];T[x][y]=T[y][x]=1;w[x^y]++;total++}
        ok(w.slice(1).every(x=>x<=N/2),"profile bound");out.profileChecks++;
        let sumC=0,sumE=0,admit=0,chosen=null;
        for(let i=0;i<G;i++){
          let H=Hs[i],C=cosets[i],c=0,actual=0,clean=[];
          for(const P of C){
            let marks=0;for(let j=0;j<q;j++)for(let k=j+1;k<q;k++)marks+=T[P[j]][P[k]];
            actual+=marks;
            if(P.every(x=>S[x])){c++;if(!marks)clean.push(P)}
          }
          let e=H.reduce((s,v)=>s+w[v],0);ok(e===actual,"edge profile exact");sumC+=c;sumE+=e;
          if(c>e){admit++;ok(clean.length>=c-e,"clean");out.cleanCosetChecks++;if(!chosen)chosen={H,P:clean[0]}}
          out.profileChecks++;
        }
        ok(sumE*(N-1)===G*(q-1)*total,"mean edge count");out.expectedCountChecks++;
        ok(admit*N>=q*(sumC-sumE),"direction density");out.expectedCountChecks++;
        const etaDen=1<<R,etaQ=BigInt(etaDen)**BigInt(q);
        if(nS*etaDen>=N&&BigInt(N)>=2n*BigInt(q-1)*etaQ){
          ok(2n*BigInt(sumC*q)*etaQ>=BigInt(N*G),"cube lower bound");out.denseBudgetChecks++;
          if(4n*BigInt(total*q*(q-1))*etaQ<=BigInt(N*(N-1))){ok(4n*BigInt(admit)*etaQ>=BigInt(G),"dense admitted fraction");out.denseBudgetChecks++}
        }
        if(R===0&&2*total*q*(q-1)<=N*(N-1)){ok(2*admit>=G,"global admitted fraction");out.globalBudgetChecks++}
        if(chosen&&trial%3===0){
          let f=Array.from({length:N},(_,x)=>x?rnd(2):0),u=Array.from({length:N},()=>rnd(2));
          let {H,P}=chosen,s=P[0],old=(x,y,z)=>f[x^y]^f[x^z]^f[y^z];
          let g=(x,y)=>f[x^y]^u[x]^u[y]^T[x][y];
          let pts=H.concat(H.map(x=>(x^s)+N));
          function tri(a,b,c){let arr=[a,b,c],lo=arr.filter(x=>x<N),hi=arr.filter(x=>x>=N).map(x=>x-N);
            if(!lo.length)return old(...hi);if(!hi.length)return old(...lo);
            if(lo.length===2)return g(lo[0]^hi[0],lo[1]^hi[0]);
            return g(hi[0]^lo[0],hi[1]^lo[0]);}
          choose4(pts,(a,b,c,d)=>{ok((tri(a,b,c)^tri(a,b,d)^tri(a,c,d)^tri(b,c,d))===0,"lift tetrahedron");out.liftTetrahedra++})
        }
      }
    }
    let num=m===3?128:24;
    for(let j=0;j<num;j++){
      let f=Array.from({length:N},(_,x)=>x===0?0:m===3?(j>>(x-1))&1:rnd(2));
      let parity=f.reduce((s,x)=>s^x,0);
      for(let x=0;x<N;x++)for(let z=0;z<N;z++){
        let s=0;for(let y=0;y<N;y++)s^=f[x^y]&f[y^z];
        ok(s===(x===z?parity:0),"convolution square");out.squareEntries++
      }
      if(parity)out.oddRankCases++;
      // Mobius top coefficient equals parity; a mixed degree-m coefficient survives switching.
      let g=Array.from({length:N},()=>rnd(2)),h=Array.from({length:N},()=>rnd(2));
      let mixed=0,mask=N-2;
      for(let x of [0,1])for(let y=mask;;y=(y-1)&mask){
        mixed^=f[x^y]^g[x]^h[y];if(!y)break;
      }
      ok(mixed===parity,"mixed top coefficient");out.degreeChecks++;
    }
  }
  return out
};
console.log(JSON.stringify(audit()));
