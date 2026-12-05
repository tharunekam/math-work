// Independent maximum-apex replay for unsigned support on at most eight labels.
function censusLarge(n,O,need,part=-1) {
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

  const old=Math.max(...O.map(t=>32-Math.clz32(t))), w=n-1, both=n>=old+2;
  if(n<=old || n>11)throw Error("expected an exterior point");
  const bcount=x=>{let c=0;while(x){c+=ones(Number(x&0xffffffffn));x>>=32n}return c};
  const ord=x=>31-Math.clz32(x&-x);
  let trials=0,seeds=0;
  for(let z=both?n-2:0;z<n-1;z++){
    const W=1<<w,Z=1<<z, oldMasks=Array.from({length:1<<n},(_,i)=>i).filter(v=>!(v&(W|Z)));
    const tr=oldMasks.filter(v=>ones(v)===3),te=oldMasks.filter(v=>ones(v)===4),fi=oldMasks.filter(v=>ones(v)===5);
    const tm=new Map(tr.map((t,j)=>[t,1n<<BigInt(j)])),cm=new Map(te.map((t,j)=>[t,1n<<BigInt(j)]));
    const boundary=(t,lookup)=>{let ret=0n;for(let p=t;p;p&=p-1)ret^=lookup.get(t^(p&-p));return ret};
    const tb=te.map(t=>boundary(t,tm)),fb=fi.map(t=>boundary(t,cm));
    let target=0n,link=0n;
    for(let t of O)if(!(t&W)){if(t&Z)link^=tm.get(t^Z);else target^=cm.get(t)}
    const R=[],G=[], tg=te.map((t,j)=>1n<<BigInt(j)),sg=tr.map((t,j)=>1n<<BigInt(j));
    function split(H){
      seeds++;
      let h=bcount(H),r=R.length,delta=18-r-h;if(delta<0)return;
      if(both&&H===0n)return;
      const inside=[],outside=[];for(let j=0;j<te.length;j++)(H&tg[j]?inside:outside).push(j);
      function select(list,i,k,db,bits,done){
        if(!k){done(db,bits);return}
        for(let j=i;j<=list.length-k;j++){let t=list[j];G.push(t);select(list,j+1,k-1,db^tb[t],bits|tg[t],done);G.pop()}
      }
      for(let g=both?2:0;g<=10-r;g++){
        if(!both&&(n-1)*g<5*(r+g))continue;
        for(let k=0;k<=g;k++){
          const desired=delta-2*k;
          if(desired<0||g-k>h||k>outside.length||Math.abs(desired-bcount(link))>4*g||((desired^bcount(link))&1))continue;
          if(both&&((desired>0&&desired<4)||g+desired<8))continue;
          select(inside,0,g-k,link,0n,(db,gb)=>{
            select(outside,0,k,db,gb,(e,bits)=>{
              trials++;if(bcount(e)!==desired)return;
              const F=R.slice();for(let j of G)F.push(Z|te[j]);
              for(let j=0;j<te.length;j++)if((H^bits)&tg[j])F.push(W|te[j]);
              for(let j=0;j<tr.length;j++)if(e&sg[j])F.push(W|Z|tr[j]);
              if(F.length!==18)throw Error('top count');
              let used=0,d=Array(n).fill(0),noW=Array(n).fill(0);
              for(let t of F){used|=t;for(let p=t;p;p&=p-1){let j=ord(p);d[j]++;if(!(t&W))noW[j]++}}
              if(used!==full||d.some((v,i)=>i>=old&&v<8))return;
              if(!both&&noW.indexOf(Math.max(...noW))!==z)return;
              audit(F);
            })
          });
        }
      }
    }
    function walk(left,start,H,cap){
      const minimum=both?(cap>=7?6:(cap>=3?4:0)):0;
      if(bcount(H)>18-R.length+4*left-minimum)return;
      if(!left){split(H);return}
      for(let j=start;j<=fi.length-left;j++){R.push(fi[j]);walk(left-1,j+1,H^fb[j],cap);R.pop()}
    }
    for(let r=0;r<=(both?7:4);r++)if(part<0||r===part)walk(r,0,target,r);
  }
  stats.seeds=seeds;stats.trials=trials;
  return stats;
}
module.exports={censusLarge};
