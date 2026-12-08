'use strict';
function probeLowChordPlanes(M,R) {
  const {prime,mod,inv,k,pins,labels,det}=M,roots=Array.from({length:prime},()=>[]);
  for(let i=0;i<prime;i++)roots[mod(i*i)].push(i);
  const add=(p,q)=>p.map((x,i)=>mod(x+q[i])),dist=(p,q)=>mod((p[0]-q[0])**2+k*(p[1]-q[1])**2);
  const p=pins[0],e=pins[1].map((v,j)=>mod(v-p[j])),f=pins[2].map((v,j)=>mod(v-p[j])),id=inv(mod(2*k*det(e,f)));
  function seedLengths(x,y) {const t=mod(x*x+k*y*y);return labels.map(a=>mod(a[0]+a[1]*x+a[2]*y+a[3]*t));}
  function valid(w,L) {
    const id4=w&7,id3=(w>>3)&7,id2=(w>>6)&7,id1=(w>>9)&7,id0=(w>>12)&7;
    const a=mod(L[id0]-L[id1]),b=mod(L[id0]-L[id2]);
    const v=[mod(k*mod(f[1]*a-e[1]*b)*id),mod((e[0]*b-f[0]*a)*id)];
    return [id0,id1,id2,id3,id4].every((h,j)=>dist(v,pins[j])===L[h]);
  }
  const out=[];for(const [line,words] of R.planes) {
    const [c,a,b,h]=line.split(',').map(Number),W=R.univ.concat(words);let poles=0,count=0;
    let best=null;
    for(let x=0;x<prime&&count<8;x++){
      const c0=mod(c+a*x+h*x*x),A=mod(h*k);let ys;
      if(A){const d=mod(b*b-4*A*c0),v=inv(mod(2*A));ys=roots[d].map(s=>mod((s-b)*v));}
      else if(b) ys=[mod(-c0*inv(b))]; else ys=c0?[]:Array.from({length:prime},(_,i)=>i);
      for(const y of ys){const L=seedLengths(x,y);
        if(!L.every(Boolean)||new Set(L).size!==8){poles++;continue;}
        count++;const ids=W.filter(w=>valid(w,L));
        if(!best||ids.length<best.words.length)best={x,y,words:ids};
        if(count>=8)break;
      }
    }
    out.push({line,linearWords:words.length,probe:best,...(!best?{degenerate:poles}:{} )});
  }
  return out;
}
module.exports={probeLowChordPlanes};