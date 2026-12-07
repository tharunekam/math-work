function replay(maxT){
 function prime(n){for(let j=2;j*j<=n;++j)if(n%j===0)return false;return n>=2}
 function pp(a,d,p){let r=1;for(;d;d=Math.floor(d/2),a=a*a%p)if(d%2)r=r*a%p;return r}
 function oneT(t,k0,needed){
  let p=k0*t+1;while(!prime(p))p+=t;
  const f=[];for(let j=2,z=t;j<=z;j++){if(z%j===0){f.push(t/j);while(z%j===0)z/=j}}
  let g=1;for(let e=2;g===1;++e){let z=pp(e,(p-1)/t,p);if(z>1&&f.every(d=>pp(z,d,p)!==1))g=z}
  const z=[1];for(let i=1;i<t;i++)z.push(z[i-1]*g%p);
  const zi=z.map((_,i)=>z[(t-i)%t]);const old=new Uint8Array(p);const oc=[];
  for(let i=1;i<=Math.floor(t/2);i++){const a=(2-z[i]-zi[i]+2*p)%p;if(!a||old[a])throw Error("old collapse");old[a]=1;oc.push(a)}
  const inv=new Int32Array(p);inv[1]=1;for(let i=2;i<p;i++)inv[i]=p-((Math.floor(p/i)*inv[p%i])%p);
  const bins=new Uint16Array(p),used=new Int32Array(t),ps=new Set(needed.map(a=>a[2]));const best={};for(const s of ps)best[s]=0;
  let candidates=0;
  for(const d of oc)for(let x=0;x<p;x++){if(x===1)continue;const y=(1+d*inv[(x-1+p)%p])%p;if((x===0&&y===0)||(x*y)%p===1)continue;
   candidates++;let hits=0,usedN=0,doubles=0;
   for(let j=0;j<t;j++){const l=((x-z[j]+p)*(y-zi[j]+p))%p;if(old[l])hits++;else {if(!bins[l])used[usedN++]=l;bins[l]++;if(bins[l]===2)doubles++;if(bins[l]>2)throw Error("multiplicity")}}
   for(const s of ps){const two=Math.min(s,doubles),ones=Math.min(s-two,usedN-doubles);best[s]=Math.max(best[s],hits+2*two+ones)}
   for(let j=0;j<usedN;j++)bins[used[j]]=0;
  }
  return {t,p,g,old:oc.length,candidates,best}
 }
 const results=[];
 for(let t=3;t<=maxT;t++){let a=[];for(let h=3;h<=t;h++)for(let n=Math.max(11,t,h+1);3*h>2*n;n++)a.push([n,h,Math.floor(n/2)-Math.floor(t/2)]);
  if(!a.length)continue;
  let checked=[],survivors=a;for(const k of [3,17,67,151,277,673]){const r=oneT(t,k,survivors);checked.push(r);survivors=survivors.filter(([n,h,s])=>r.best[s]>=h);if(!survivors.length)break}
  results.push({t,tuples:a.length,checked,survivors});
 }
 return results;
}
const rows = replay(51);
const margins = rows.map(r => {
  let minimum = Infinity, maxN = 0;
  for (let h = 3; h <= r.t; ++h)
    for (let n = Math.max(11,r.t,h+1); 3*h > 2*n; ++n) {
      const s = Math.floor(n/2)-Math.floor(r.t/2);
      const cap = Math.min(...r.checked.map(c => c.best[s]).filter(x => x !== undefined));
      minimum = Math.min(minimum,h-cap);
      maxN = Math.max(maxN,n);
    }
  return [r.t,minimum,maxN];
});
const result = {
  input:"11<=n, h<=t<=n, h<n, 3h>2n, 8<=t<=51",
  total_tuples:rows.reduce((k,r)=>k+r.tuples,0),
  total_candidates:rows.reduce((k,r)=>k+r.checked.reduce((j,c)=>j+c.candidates,0),0),
  minimum_margin:Math.min(...margins.map(r=>r[1])),
  maximum_n:Math.max(...margins.map(r=>r[2])),
  survivors:rows.flatMap(r=>r.survivors),orders:rows,minimum_order_margins:margins,
};
if (result.total_tuples!==4167 || result.total_candidates!==114093 || result.minimum_margin!==1 || result.survivors.length)
  throw Error("incomplete strict majority census");
console.log(JSON.stringify(result,null,2));
