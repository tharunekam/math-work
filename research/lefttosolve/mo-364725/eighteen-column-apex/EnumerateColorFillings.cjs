// Enumerate selected five-sets with a prescribed unsigned tetrahedral boundary.
function enumerate(n,O,B,exteriorMin,audit) {
const ones=x=>{x-=x>>>1&0x55555555;x=(x&0x33333333)+(x>>>2&0x33333333);return ((x+(x>>>4)&0x0f0f0f0f)*0x01010101)>>>24};
const bitNo=x=>31-Math.clz32(x),usedO=O.reduce((v,x)=>v|x,0),full=(1<<n)-1;
if(n<=8){
  for(let w=0;w<n;w++){
    let U=Array.from({length:1<<n},(_,i)=>i).filter(t=>!(t>>w&1)),tet=U.filter(t=>ones(t)===4),five=U.filter(t=>ones(t)===5),idx=new Map(tet.map((t,j)=>[t,j]));
    const boundary=list=>{let l=0,h=0;for(let t of list){let j=idx.get(t);if(j<32)l^=1<<j;else h^=1<<(j-32)}return[l,h]};
    const bds=five.map(f=>{let ts=[];for(let x=f;x;x&=x-1)ts.push(f^(x&-x));return boundary(ts)});
    const [l0,h0]=boundary(O.filter(t=>!(t>>w&1))),R=[],maxR=B-Math.ceil(5*B/n);
    function go(start,l,h){if(R.length+ones(l)+ones(h)===B){let F=R.slice();for(let x=l;x;x&=x-1)F.push(tet[bitNo(x&-x)]|1<<w);for(let x=h;x;x&=x-1)F.push(tet[32+bitNo(x&-x)]|1<<w);
      let deg=Array(n).fill(0),ground=0;for(let f of F){ground|=f;for(let x=f;x;x&=x-1)deg[bitNo(x&-x)]++}
      if(ground===full && deg.indexOf(Math.max(...deg))===w && deg.every((v,i)=>(usedO>>i&1)||!exteriorMin||v>=8))audit(F);
    }
    if(R.length===maxR)return;
    for(let k=start;k<five.length;k++){R.push(five[k]);go(k+1,l^bds[k][0],h^bds[k][1]);R.pop()}
    }
    go(0,l0,h0);
  }

return;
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
      let h=bcount(H),r=R.length,delta=B-r-h;if(delta<0)return;
      if(both&&H===0n)return;
      const inside=[],outside=[];for(let j=0;j<te.length;j++)(H&tg[j]?inside:outside).push(j);
      function select(list,i,k,db,bits,done){
        if(!k){done(db,bits);return}
        for(let j=i;j<=list.length-k;j++){let t=list[j];G.push(t);select(list,j+1,k-1,db^tb[t],bits|tg[t],done);G.pop()}
      }
      for(let g=both?2:0;g<=B-8-r;g++){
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
              if(F.length!==B)throw Error('top count');
              let used=0,d=Array(n).fill(0),noW=Array(n).fill(0);
              for(let t of F){used|=t;for(let p=t;p;p&=p-1){let j=ord(p);d[j]++;if(!(t&W))noW[j]++}}
              if(used!==full||d.some((v,i)=>i>=old&&exteriorMin&&v<8))return;
              if(!both&&noW.indexOf(Math.max(...noW))!==z)return;
              audit(F);
            })
          });
        }
      }
    }
    function walk(left,start,H,cap){
      const minimum=0;
      if(bcount(H)>B-R.length+4*left-minimum)return;
      if(!left){split(H);return}
      for(let j=start;j<=fi.length-left;j++){R.push(fi[j]);walk(left-1,j+1,H^fb[j],cap);R.pop()}
    }
    for(let r=0;r<=(both?B-10:4);r++)if(part<0||r===part)walk(r,0,target,r);
  }

}
module.exports={enumerate};
