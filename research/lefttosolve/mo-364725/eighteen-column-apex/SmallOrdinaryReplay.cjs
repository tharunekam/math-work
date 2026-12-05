// Independent maximum-apex replay for unsigned support on at most eight labels.
function censusSmall(n,O,need) {
  const ones=x=>{x-=x>>>1&0x55555555;x=(x&0x33333333)+(x>>>2&0x33333333);return ((x+(x>>>4)&0x0f0f0f0f)*0x01010101)>>>24};
  const bitNo=x=>31-Math.clz32(x), choose=(n,k)=>{let v=1;for(let i=1;i<=k;i++)v=v*(n+1-i)/i;return v};
  const stats={n,need,fill:0,dense:0,boards:0,dependent:0,disconnected:0,trivalent:0,units:0,misses:0};
  const usedO=O.reduce((v,x)=>v|x,0), full=(1<<n)-1, all=(1<<18)-1;
  function rank(rows,skip) {
    const p=new Int32Array(18);let rank=0;
    for(let i=0;i<rows.length;i++)if(!skip[i]){let x=rows[i][0];while(x){let j=bitNo(x);if(p[j])x^=p[j];else{p[j]=x;rank++;break}}if(rank===18)return rank}
    return rank;
  }
  function window(rows,skip) {
    stats.boards++;
    if(rank(rows,skip)<18){stats.dependent++;return}
    const parent=Array.from({length:18},(_,i)=>i), sg=Array(18).fill(0);
    const root=(i)=>{let s=0;while(parent[i]!==i){s^=sg[i];i=parent[i]}return [i,s]};
    const ds=[], hs=[];let comps=18,hi=false;
    for(let i=0;i<rows.length;i++)if(!skip[i]){const [m,p]=rows[i], sz=ones(m);if(sz===2){
      const v=m&-m,w=m^v;ds.push([m,p]);let [j,a]=root(bitNo(v)),[k,b]=root(bitNo(w));
      if(j!==k){parent[k]=j;sg[k]=1^a^b^Number(!!(p&v))^Number(!!(p&w));comps--}
    }else{hi||=sz>3;if(sz&1)hs.push([m,p])}}
    if(comps!==1){stats.disconnected++;return}
    if(!hi){stats.trivalent++;return}
    let g=0;for(let i=0;i<18;i++)if(root(i)[1])g|=1<<i;
    const score=(s)=>hs.some(([m,p])=>Math.abs(ones(m)-2*ones(m&(p^s)))===1);
    if(score(g)){stats.units++;return}
    for(let s=0;s<(1<<17);s++)if(score(s)){let seen=1,old=0;while(old!==seen){old=seen;for(let [m,p] of ds)if((seen&m)&&ones(m&(s^p))===1)seen|=m}if(seen===all){stats.units++;return}}
    stats.misses++;if(stats.misses===1)stats.first=rows.filter((_,i)=>!skip[i]);
  }
  function audit(F){
    stats.fill++;let r=new Map;
    for(let j=0;j<18;j++){let f=F[j],o=0;for(let p=f;p;p&=p-1,o++){
      let t=f^(p&-p), a=r.get(t);if(!a){a=[0,0];r.set(t,a)}a[0]|=1<<j;if(!(o&1))a[1]|=1<<j;
    }}
    const rows=Array.from(r.values()).filter(e=>ones(e[0])>=2);
    if(rows.length<need)return;stats.dense++;let d=rows.length-need;
    const skip=new Uint8Array(rows.length);
    if(rank(rows,skip)<18){let v=choose(rows.length,d);stats.boards+=v;stats.dependent+=v;return}
    function drop(start,k){if(!k){window(rows,skip);return}for(let i=start;i<=rows.length-k;i++){skip[i]=1;drop(i+1,k-1);skip[i]=0}}
    drop(0,d);
  }
  for(let w=0;w<n;w++){
    let U=Array.from({length:1<<n},(_,i)=>i).filter(t=>!(t>>w&1)),tet=U.filter(t=>ones(t)===4),five=U.filter(t=>ones(t)===5),idx=new Map(tet.map((t,j)=>[t,j]));
    const boundary=list=>{let l=0,h=0;for(let t of list){let j=idx.get(t);if(j<32)l^=1<<j;else h^=1<<(j-32)}return[l,h]};
    const bds=five.map(f=>{let ts=[];for(let x=f;x;x&=x-1)ts.push(f^(x&-x));return boundary(ts)});
    const [l0,h0]=boundary(O.filter(t=>!(t>>w&1))),R=[],maxR=18-Math.ceil(90/n);
    function go(start,l,h){if(R.length+ones(l)+ones(h)===18){let F=R.slice();for(let x=l;x;x&=x-1)F.push(tet[bitNo(x&-x)]|1<<w);for(let x=h;x;x&=x-1)F.push(tet[32+bitNo(x&-x)]|1<<w);
      let deg=Array(n).fill(0),ground=0;for(let f of F){ground|=f;for(let x=f;x;x&=x-1)deg[bitNo(x&-x)]++}
      if(ground===full && deg.indexOf(Math.max(...deg))===w && deg.every((v,i)=>(usedO>>i&1)||v>=8))audit(F);
    }
    if(R.length===maxR)return;
    for(let k=start;k<five.length;k++){R.push(five[k]);go(k+1,l^bds[k][0],h^bds[k][1]);R.pop()}
    }
    go(0,l0,h0);
  }
  return stats;
}
module.exports={censusSmall};
