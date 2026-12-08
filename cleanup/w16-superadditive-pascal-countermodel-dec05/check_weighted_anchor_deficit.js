function verify() {
  const pop=x=>{let n=0;for(;x;x&=x-1)n++;return n;};
  let graphs=0, anchors=0, exteriorVertices=0, incidenceChecks=0, thresholdChecks=0;
  const rows=[];
  for(let n=2;n<=6;n++){
    let es=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)es.push([i,j]);
    for(let mask=0;mask<(1<<es.length);mask++){
      graphs++; const R=Array(n).fill(0),B=Array(n).fill(0),full=(1<<n)-1;
      for(let e=0;e<es.length;e++)if(mask>>e&1){const [i,j]=es[e];R[i]|=1<<j;R[j]|=1<<i}
      for(let i=0;i<n;i++)B[i]=full^R[i]^(1<<i);
      let tr=0,tb=0;
      for(const [i,j] of es)if(R[i]>>j&1)tr=Math.max(tr,pop(R[i]&R[j]));else tb=Math.max(tb,pop(B[i]&B[j]));
      for(let S=1;S<full;S++){
        const m=pop(S);if(m<2)continue;
        let clique=true;for(let i=0;i<n;i++)if((S>>i&1)&&pop(R[i]&S)!==m-1){clique=false;break}
        if(!clique)continue;anchors++;
        for(let v=0;v<n;v++)if(!(S>>v&1)){
          exteriorVertices++;
          const bv=B[v]&S,rv=R[v]&S,b=pop(bv),k=pop(rv),W=B[v]&~S,d=pop(W);
          let red=0,blue=0,mass=0,L=0;
          for(let j=0;j<n;j++)if(rv>>j&1){const x=pop(W&R[j]);const ell=Math.max(0,pop(R[j])-tr-b-1);if(x<ell)throw Error("red pin");red+=x;L+=ell;incidenceChecks++}
          else if(bv>>j&1){const x=pop(W&B[j]);if(x>tb)throw Error("blue pin");blue+=x;incidenceChecks++}
          for(let w=0;w<n;w++)if(W>>w&1)mass+=pop(B[w]&S);
          if(mass!==k*d-red+blue)throw Error("identity");incidenceChecks++;
          for(let p=0;p<=m+1;p++){
            let defect=0;for(let w=0;w<n;w++)if(W>>w&1)defect+=Math.max(0,p-pop(B[w]&S));
            if(defect<L-b*tb-(k-p)*d)throw Error("defect");thresholdChecks++;
          }
        }
      }
    }
  }
  const R4=[0,1,4,9,18],R3=[0,1,3,6,9];
  let candidates=0,localProfiles=0,excluded=0;
  const cap=(c)=>{
    for(let P=1;P<8;P++){
      let count=0;for(let b=1;b<8;b++)if(!(b&P))count+=c[b-1];
      if(count>R4[4-pop(P)]-1-(3-pop(P)))return false;
    }
    for(const b of [1,2,4])for(let P=0;P<8;P++)if(!(P&b)){
      let count=0;for(let v=1;v<8;v++)if((v&b)&&!(v&P))count+=c[v-1];
      if(count>R3[4-pop(P)]-1)return false;
    }
    return true;
  };
  function enumC(c,left){if(c.length===6){c=c.concat(left);candidates++;if(cap(c)){localProfiles++;const s=c[0]+c[1]+c[3];const no=s>0&&s<=4;if(no)excluded++;rows.push({profile:c,singletons:s,excludedByDefect:no})}return}
    for(let i=0;i<=left;i++)enumC(c.concat(i),left-i);
  }
  enumC([],14);
  if(localProfiles!==7||excluded!==3)throw Error("profile count");
  return {graphs,anchors,exteriorVertices,incidenceChecks,thresholdChecks,candidates,localProfiles,excluded,rows};
}
console.log(JSON.stringify(verify(), null, 2));
