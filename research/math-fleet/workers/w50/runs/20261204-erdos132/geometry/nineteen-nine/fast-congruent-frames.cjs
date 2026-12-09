'use strict';
function congruentFrames(base,cap,K=9,excludeAntipodalEight=false){
 let n=0,id,seg,fa,fb,side,pop,table,epochs,entry,groups,A,B;let epoch=0;
 const W=2*(K+1)*(K+1);
 function init(m){n=m;id=Array.from({length:n},()=>new Int16Array(n));seg=[];fa=[];fb=[];side=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){id[i][j]=id[j][i]=seg.length;seg.push([i,j]);for(const [a,b]of [[i,j],[j,i]]){fa.push(a);fb.push(b);side.push(Array.from({length:n},(_,x)=>((b-a+n)%n)<((x-a+n)%n)?0:1));}}
 const L=fa.length;pop=new Uint8Array(1<<n);for(let i=1;i<pop.length;i++)pop[i]=1+pop[i&(i-1)];table=new Uint8Array(L*W);epochs=new Int32Array(L*W);entry=Array.from({length:L},()=>new Int16Array(n+1));groups=Array.from({length:K+1},()=>[]);A=new Int8Array(n);B=new Int8Array(n);}
 return arg=>{if(n!==arg.m)init(arg.m);let seed=arg.seed;for(;;){const q=base({...arg,seed});if(!q.ok)return q;const d=q.domains.slice(),rank=d.map(v=>v&(v-1)?0:32-Math.clz32(v));epoch++;if(epoch>1e9){epochs.fill(0);epoch=1;}for(const g of groups)g.length=0;
  for(let e=0;e<seg.length;e++)if(rank[e])for(let s=0;s<2;s++){const f=2*e+s,a=fa[f],b=fb[f],list=entry[f],start=f*W;let h=0;
   for(let x=0;x<n;x++)if(x!==a&&x!==b){const l=rank[id[a][x]],r=rank[id[b][x]];if(!l||!r)continue;const k=2*((K+1)*l+r)+side[f][x];if(epochs[start+k]===epoch)return {ok:false,rule:'frame-two-pins'};epochs[start+k]=epoch;table[start+k]=x;list[++h]=k;}list[0]=h;if(h)groups[rank[e]].push(f);}
  const circles=q.circles.slice();let changed=false;
  function merge(mask){for(let j=circles.length-1;j>=0;){if(pop[circles[j]&mask]>=3){mask|=circles.splice(j,1)[0];j=circles.length-1;}else j--;}circles.push(mask);}
  for(const g of groups)for(const f of g)if(!(f&1))for(const t of g)for(let parity=0;parity<2;parity++){if(f===t&&!parity)continue;const ef=entry[f],fs=f*W,ts=t*W;A[0]=fa[f];A[1]=fb[f];B[0]=fa[t];B[1]=fb[t];let h=2;
   for(let j=1;j<=ef[0];j++){const k=ef[j],v=ts+(k^parity);if(epochs[v]===epoch){A[h]=table[fs+k];B[h]=table[v];h++;}}
   if(h<3)continue;for(let i=3;i<h;i++)for(let j=2;j<i;j++){const e=id[A[i]][A[j]],c=id[B[i]][B[j]],u=d[e]&d[c];if(!u)return {ok:false,rule:'frame-distance'};if(u!==d[e]||u!==d[c]){d[e]=d[c]=u;changed=true;}}
   if(excludeAntipodalEight&&!parity&&h>=5){
    let halfTurn=false;for(let i=0;i<h&&!halfTurn;i++)for(let j=i+1;j<h;j++)if(A[i]===B[j]&&A[j]===B[i]&&A[i]!==A[j]){halfTurn=true;break;}
    if(halfTurn){const radial=Array(K+1).fill(0);for(let i=0;i<h;i++)if(A[i]!==B[i]){const v=d[id[A[i]][B[i]]];if(v&(v-1))continue;const k=32-Math.clz32(v);radial[k]|=(1<<A[i])|(1<<B[i]);if(pop[radial[k]]>=8)return {ok:false,rule:'frame-antipodal-eight'};}}
   }
   if(!parity){let seen=0;for(let j=0;j<h;j++){const z=1<<A[j];if(z&seen)continue;let C=z;for(;;){const old=C;for(let i=0;i<h;i++){const p=(1<<A[i])|(1<<B[i]);if(p&C)C|=p;}if(C===old)break;}seen|=C;if(pop[C]>=4)merge(C);}}
  }
  let mx=0;for(const c of circles)mx=Math.max(mx,pop[c]);if(mx>=cap)return {ok:false,rule:'frame-circle'+cap};if(!changed)return {...q,circles,circle:mx};seed=d;
 }};
}
module.exports={congruentFrames};