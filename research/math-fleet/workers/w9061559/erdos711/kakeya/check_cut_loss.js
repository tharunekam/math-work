"use strict";
function main() {
  let rows=0,cuts=0,good=0,zeroBad=0;
  for(let p=2;p<=55;p++) for(let d=1;d<p;d++)
    for(let k=1;(k-1)*d<p && k<=14;k++) for(let ell=1;ell<=k;ell++)
      for(const a of [...new Set([0,1,p-1,Math.floor(p/2)])]){
        let bad=0;
        for(let c=0;c<p;c++){
          const xs=Array.from({length:k},(_,t)=>(a+t*d-c+p)%p);
          let ok=false;
          for(let j=0;j+ell<=k;j++){
            if(xs.slice(j,j+ell).every((x,t)=>x===xs[j]+t*d)){ok=true;break;}
          }
          if(!ok) bad++; else good++;
          cuts++;
        }
        if(bad!==Math.max(0,2*ell-k-1)*d)throw Error("bad cut count");
        if(bad===0)zeroBad++;
        rows++;
      }
  return {rows,cuts,good,zeroBad,failures:0};
}
if(require.main===module)console.log(JSON.stringify(main()));
module.exports={main};
