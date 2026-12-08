'use strict';
// Equalities between two candidate-pair distances involve at most four real square roots.
// Signs descend recursively even if the enumerated radicands are algebraically dependent.
function certifyBankColors(bank){
 const {out,E,dist,color,oiv}=bank,{C,one,zero,add,sub,mul,neg,sign}=E,k=E.reduce([[3n,1n]]);
 const vals=oiv.slice(),pairs=[[0,1],[0,2]];for(let i=0;i<out.length;i++)for(let j=0;j<i;j++){pairs.push([i,j]);vals.push(dist(out[i].iv,out[j].iv));}
 const colors=color(vals),seen=new Map();let tests=0,maxRad=0;
 function verify(p,q){const ids=[...new Set([...p,...q])],rs=[],tab=new Map();for(const id of ids){const t=out[id].pt;if(!sign(t.rad)||!t.dir.some(v=>sign(v)!==0))continue;const key=t.rad.map(z=>z.join(',')).join(':');let a=tab.get(key);if(a===undefined){a=rs.length;tab.set(key,a);rs.push(t.rad);}tab.set('p'+id,a);}const r=rs.length;maxRad=Math.max(maxRad,r);
  const mulExt=(a,b,rad)=>{const c=Array.from({length:a.length},()=>zero);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)if(a[i].length&&b[j].length){let v=mul(a[i],b[j]);for(let h=i&j;h;h&=h-1)v=mul(v,rad[31-Math.clz32(h&-h)]);c[i^j]=add(c[i^j],v);}return c;};
  const apply=(a,b,f)=>a.map((v,i)=>f(v,b[i])),times=(a,v)=>a.map(w=>mul(w,v));
  function se(a,rad){if(!rad.length)return sign(a[0]);const d=rad.at(-1),rr=rad.slice(0,-1),m=a.length/2,u=a.slice(0,m),v=a.slice(m),x=se(u,rr),y=se(v,rr);if(!x)return y;if(!y||x===y)return x;return x*se(apply(mulExt(u,u,rr),times(mulExt(v,v,rr),d),sub),rr);}
  function quality([i,j]){const x=out[i].pt,y=out[j].pt,den=mul(x.den,y.den),v=[];
   for(let h=0;h<2;h++){const z=Array.from({length:1<<r},()=>zero);z[0]=sub(mul(x.o[h],y.den),mul(y.o[h],x.den));if(tab.has('p'+i)){const k=1<<tab.get('p'+i);z[k]=add(z[k],mul(x.dir[h],y.den));}if(tab.has('p'+j)){const k=1<<tab.get('p'+j);z[k]=sub(z[k],mul(y.dir[h],x.den));}v.push(mulExt(z,z,rs));}
   return [apply(v[0],times(v[1],k),add),mul(den,den)];}
  const [a,b]=quality(p),[c,d]=quality(q);return se(apply(times(a,d),times(c,b),sub),rs)===0;
 }
 for(let i=0;i<pairs.length;i++){const c=colors[i];if(!seen.has(c))seen.set(c,pairs[i]);else{tests++;if(!verify(seen.get(c),pairs[i]))throw Error('two distinct distances share interval color '+c);}}
 return {positions:out.length,colors:seen.size,comparisons:tests,maxRadicands:maxRad};
}
module.exports={certifyBankColors};
