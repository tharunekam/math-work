import assert from 'node:assert/strict';
function normalizePerms(p) {
 const inv=Array.from({length:p},(_,i)=>Array.from({length:p},(_,k)=>k).find(k=>i*k%p===1)||0);
 const mod=x=>(x%p+p)%p; function enc(v){let n=0;for(let i=2;i<p;i++)n=n*p+v[i];return n}
 const done=new Set, reps=[];function walk(x,mask){if(x.length<p){for(let j=2;j<p;j++)if(!(mask>>j&1))walk([...x,j],mask|1<<j);return}
 if(done.has(enc(x)))return;reps.push(x);
 for(let d=1;d<p;d++)for(let b=0;b<p;b++){let h=inv[mod(x[(b+d)%p]-x[b])],v=[];
 for(let j=0;j<p;j++)v.push(mod((x[(b+j*d)%p]-x[b])*h));done.add(enc(v))}
 }
 walk([0,1],3);return {reps,normalized:done.size}
}
function subsetProducts(p, perm) {
 const n=1<<p,popc=new Uint8Array(n),sums=new Uint32Array(n),ed=Array.from({length:p},()=>Array(p).fill(0)),slope=Array.from({length:p},()=>Array(p).fill(0));
 const inv=Array.from({length:p},(_,i)=>Array.from({length:p},(_,k)=>k).find(k=>i*k%p===1)||0), md=x=>(x%p+p)%p;
 for(let i=0;i<p;i++)for(let j=i+1;j<p;j++){let x=j-i,y=md(perm[j]-perm[i]);ed[i][j]=ed[j][i]=1<<md(x*y);slope[i][j]=slope[j][i]=1<<md(y*inv[x]);}
 for(let m=1;m<n;m++){let l=m&-m, i=31-Math.clz32(l),u=m-l, h=sums[u];popc[m]=popc[u]+1;for(let j=i+1;j<p;j++)if(u>>j&1)h|=ed[i][j];sums[m]=h}
 return {n,popc,sums,ed,slope}
}
const p=11,{reps,normalized}=normalizePerms(p);
assert.equal(normalized,362880);
assert.equal(reps.length,3347);
const minima=Array(p+1).fill(p+1),sharp=Array(p+1).fill(0);
const possible={},survivors=[],examples=[];
let exactSupports=0,fullRows=0,checks=0;
for(let r=0;r<reps.length;r++){
  const {n,popc,sums}=subsetProducts(p,reps[r]), odd=[];
  for(let s=1;s<n;s++){
    const size=popc[s],col=popc[sums[s]];
    minima[size]=Math.min(minima[size],col);
    assert(col>=Math.floor(size/2));
    if(col===Math.floor(size/2)){
      sharp[size]++;if(size%2)odd.push(s);
      if(size===p){
        fullRows++;
        assert.deepEqual(reps[r],Array.from({length:p},(_,i)=>i));
      }
    }
    checks++;
  }
  for(const s of odd)for(const t of odd){
    if((s&t)!==t||s===t)continue;
    const u=popc[s],v=popc[t];
    const key=[u,v].join(',');
    possible[key]=(possible[key]??0)+1;
    const capacity=Math.floor(((u+v)*(u+v-1)/2-v-1)/(u+v));
    assert.equal(capacity,popc[sums[s]]+popc[sums[t]]);
    if(v>1||u-2<=capacity)survivors.push([r,s,t,capacity]);
  }
}
assert.equal(fullRows,1);
assert.deepEqual(sharp,[0,36817,184085,0,7718,151,29,0,0,0,13,1]);
assert.deepEqual(minima.slice(1),[0,1,2,2,2,3,4,5,5,5,5]);
assert.deepEqual(survivors,[]);
console.log(JSON.stringify({normalized,orbits:reps.length,nonempty_supports:checks,orderwise_minima:minima.slice(1),orderwise_equalities:sharp.slice(1),odd_nested:possible,uncovered:survivors},null,2));
