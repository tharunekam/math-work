'use strict';

// BigInt audit of symmetric-difference separation, changing template prefixes,
// full labels, and exact nonintegral prime offsets. Analytic estimates are in the note.
function checkTemplateRows(){
  const ps=[2n,3n,5n,7n,11n,13n,17n,19n,23n,29n,31n];
  const labels=[{a:1n,phi:1n,y:1n,mask:0}];
  for(const r of ps){
    const size=labels.length;
    for(let i=0;i<size;i++){
      const z=labels[i];labels.push({a:z.a*r,phi:z.phi*(r-1n),y:r,mask:size|i});
    }
  }
  const counter={allPairs:0,templateTriangles:0,movingPrefixPairs:0,
    mixedEditPairs:0,positiveSupportParents:0,bothEditParents:0,
    trueOrderedChildren:0,subunitChildren:0,multiChildRows:0};
  const ensure=(v,t)=>{if(!v)throw Error(t);};
  function pref(mask,y){let v=0;for(let i=0;i<ps.length;i++)if(ps[i]<=y && (mask&(1<<i)))v|=1<<i;return v;}
  const profiles=[0,1,85,170,255,0x555,0x7ff,0x34b,0x66c];
  for(let i=0;i<256;i++)for(let j=0;j<i;j++){
    const A=labels[i],B=labels[j],diff=labels[i^j].a;
    const u=A.phi*B.a-B.phi*A.a,abs=u>=0n?u:-u;
    const max=A.phi*B.a>B.phi*A.a?A.phi*B.a:B.phi*A.a;
    ensure(abs>0n && abs*diff>=max,'strict Euler symmetric-difference separation');
    counter.allPairs++;
    for(const S of profiles){
      const M=pref(S,A.y),N=pref(S,B.y),support=labels[M^N].a;
      const lo=labels[M].a<labels[N].a?labels[M].a:labels[N].a;
      const hi=labels[M].a>labels[N].a?labels[M].a:labels[N].a;
      ensure(lo*support===hi,'exact nested prefix length');
      ensure(diff<=labels[i^M].a*support*labels[j^N].a,'multiplicative triangle bound');
      counter.templateTriangles++;
      if(M!==N)counter.movingPrefixPairs++;
      if((i&~M) && (M&~i) && (j&~N) && (N&~j))counter.mixedEditPairs++;
    }
  }
  const tails=[];for(let q=2;q<401;q++){let prime=true;for(let f=2;f*f<=q;f++)if(q%f===0){prime=false;break;}if(prime)tails.push(BigInt(q));}
  for(const [a,b] of [[3n,4n],[5n,8n],[13n,21n],[7n,15n],[14n,22n],[841n,1760n],[1592n,3015n]]){
    for(const A of labels){
      const defect=b*A.phi-a*A.a;
      if(defect<=0n)continue;
      for(const S of profiles){
        const M=pref(S,A.y),D=labels[M^A.mask].a;
        if(D**5n*defect**2n>(b*A.phi)**2n)continue; // α=2/5
        counter.positiveSupportParents++;
        if((M&~A.mask) && (A.mask&~M))counter.bothEditParents++;
        let row=0,micro=0;
        for(const p of tails){
          if(p<=A.y)continue;
          const vnum=p*defect-b*A.phi;
          if(vnum<=0n || vnum>b*A.a)continue;
          ensure(vnum===b*A.phi*(p-1n)-a*A.a*p,'true offset and child');
          row++;counter.trueOrderedChildren++;
          if(vnum<defect){micro++;counter.subunitChildren++;}
        }
        ensure(micro<=1,'single subunit successor');
        if(row>1)counter.multiChildRows++;
      }
    }
  }
  for(const [key,value]of Object.entries(counter))ensure(value>0,'positive control: '+key);
  return counter;
}
console.log(JSON.stringify(checkTemplateRows(),null,2));
