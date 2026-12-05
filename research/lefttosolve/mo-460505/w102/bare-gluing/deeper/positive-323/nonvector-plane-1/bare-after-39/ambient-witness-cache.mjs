export function makeAmbientProbe(full,seedRows=[]){
  const seeds=new Set(seedRows.map(s=>s[1]*2187+s[2]));
  return (A,signs,limit)=>{
    const D=new Int16Array(2187).fill(-1);for(const [d,t] of signs)D[d]=t;
    for(const key of seeds){
      const a=Math.floor(key/2187),b=key%2187,points=[0,a,b],seen=new Set(points),joins=[];
      let open=false;
      for(let i=1;i<points.length&&points.length<28;i++)for(let j=0;j<i&&points.length<28;j++){
        const x=points[i],y=points[j],d=A.axis(x,y),t=D[d];if(t<0){open=true;continue;}
        const z=A.minus(t,A.plus(x,y));if(!seen.has(z)){seen.add(z);points.push(z);joins.push([x,y,d,t,z]);}
      }
      if(points.length===28||!open&&points.length>3&&points.length<27)return {witnesses:[{seed:[0,a,b],points,joins,reason:points.length===28?'above-27':'proper-completely-closed'}]};
    }
    const r=full(A,signs,limit);
    if(r.witnesses.length){const [o,a,b]=r.witnesses[0].seed;seeds.add(a*2187+b);}
    return r;
  };
}
