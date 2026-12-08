function auditOriginalPairStage() {
  let masks=0, certifiedLists=0, selectedPairs=0, originalCoverage=0, checkedCells=0, testedRows=0;
  const W=4,H=3,P=19,p=7;
  const val=(n,b)=>((n%b)+b)%b;
  const inv=(n,b)=>{for(let k=1;k<b;k++)if(val(k*n,b)===1)return k;throw Error('inverse');};
  for(let mask=0;mask<(1<<(W*H));mask++){
    masks++;
    const has=(x,y)=>Boolean(mask&(1<<(x*H+y)));
    const all=Array.from({length:W*H},(_,i)=>i).filter(i=>has(Math.floor(i/H),i%H));
    const row=x=>Array.from({length:H},(_,i)=>i).filter(y=>has(x,y));
    for(const [h,T,u] of [[2,5,1],[3,2,1],[3,3,2]]) {
      if(H*H*u>h*(h-1)*T)throw Error('invalid extraction budget');
      const thin=all.filter(k=>row(Math.floor(k/H)).length<h);
      let live=all.filter(k=>row(Math.floor(k/H)).length>=h);
      const list=[];
      while(live.length>=T){
        let best=[],chosen;
        for(let s=0;s<H;s++)for(let t=0;t<H;t++)if(s!==t){
          const hit=live.filter(k=>has(Math.floor(k/H),s)&&has(Math.floor(k/H),t));
          if(hit.length>best.length){best=hit;chosen=[s,t];}
        }
        if(best.length<u)throw Error('false incidence floor');
        const [s,t]=chosen, xs=Array.from({length:W},(_,j)=>j).filter(k=>has(k,s)&&has(k,t));
        if(xs.length*H<u)throw Error('false pair density');
        list.push({s,t,xs});live=live.filter(k=>!best.includes(k));
      }
      const err=new Set([...thin,...live]),keep=all.filter(k=>!err.has(k));
      if(err.size>=W*(h-1)+T||list.length*u>all.length)throw Error('cover totals');
      if(!keep.every(k=>list.some(({xs})=>xs.includes(Math.floor(k/H)))))throw Error('missing pair');
      certifiedLists++;selectedPairs+=list.length;originalCoverage+=keep.length;
      // An arbitrary vector-valued affine row at each *original* horizontal
      // position. Two components, and no globally polynomial horizontal law.
      const f=(k,y,v)=>val(3*k*k+mask*(v+1)+(2*k*k*k+v*k+1)*y,p);
      for(let d=1;d<=4;d++)for(let origin=0;origin<P;origin++){
        const block=Array.from({length:4},(_,j)=>val(origin+j*d,P));
        for(const {s,t,xs} of list) {
          const js=block.flatMap((k,j)=>xs.includes(k)?[j]:[]);
          if(js.length<2)continue;
          const [j0,j1]=js;
          let valid=true;
          const coeff=[];
          for(let v=0;v<2;v++){
            const fit=y=>{const step=val((f(block[j1],y,v)-f(block[j0],y,v))*inv(j1-j0,p),p);
              return [val(f(block[j0],y,v)-step*j0,p),step];};
            const [a,b]=fit(s),[c,e]=fit(t);
            if(!js.every(j=>val(a+b*j,p)===f(block[j],s,v)&&val(c+e*j,p)===f(block[j],t,v)))valid=false;
            const C=val((c-a)*inv(t-s,p),p),D=val((e-b)*inv(t-s,p),p);
            coeff.push([val(a-s*C,p),val(b-s*D,p),C,D]);
          }
          if(!valid)continue;
          checkedCells++;
          for(const j of js)for(let y=0;y<H;y++)if(has(block[j],y)&&!err.has(block[j]*H+y)){
            for(let v=0;v<2;v++){
              const [A,B,C,D]=coeff[v];if(val(A+B*j+C*y+D*j*y,p)!==f(block[j],y,v))throw Error('interpolation');
            }
            testedRows++;
          }
        }
      }
    }
  }
  let numeric=0;
  for(let D=1n;D<=11n;D++)for(let H=16n*D;H<=64n*D;H+=D)for(let z=1n;z<=70n;z++){
    const W=(8192n*D**3n+H-1n)/H+z, P=24n*W, h=H/(8n*D)+1n,T=W*H/(8n*D),u=W*H/(4096n*D**3n);
    if(u===0n||H*H*u>h*(h-1n)*T||(W*(h-1n)+T)*4n*D>W*H||
       P*H>196608n*D**3n*u||(W*H/u)>8192n*D**3n) throw Error('rounding');
    numeric++;
  }
  return {masks,certifiedLists,selectedPairs,originalCoverage,checkedCells,testedRows,numeric};
}

console.log(JSON.stringify(auditOriginalPairStage()));
