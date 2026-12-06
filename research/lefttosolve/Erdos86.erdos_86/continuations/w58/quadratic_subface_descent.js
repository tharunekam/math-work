'use strict';

// node quadratic_subface_descent.js
const receipt={binaryCrossTables:0, exactSamplingControls:0, literalFaces:0,
  balancedMixedFaceChecks:0, zeroWithinSet:0, literalEdgeTests:0,
  literalSquareTests:0, sharpness:[]};
function check(ok,message){if(!ok)throw Error(message);}
function pop(x){let n=0;while(x){n++;x&=x-1;}return n;}
function submasks(mask,visit){let s=mask;for(;;){visit(s);if(s===0)break;s=(s-1)&mask;}}
function choose(n,k){let ans=1;for(let j=1;j<=k;j++)ans=ans*(n-j+1)/j;return ans;}
for(let a=1;a<=4;a++)for(let b=1;b<=Math.min(a,3);b++){
  for(let tab=0;tab<2**(a*b);tab++){
    const cross=pop(tab),B=(1<<b)-1;receipt.binaryCrossTables++;
    for(let z=0;z<=b;z++) {
      let count=0,kept=0;
      submasks(B,mask=>{if(pop(mask)!==z)return;count++;for(let j=0;j<b;j++)if(mask&(1<<j))
        for(let i=0;i<a;i++)kept+=(tab>>(i*b+j))&1;});
      check(count===choose(b,z)&&kept*b===cross*z*count,'cross survival');
      check(z*(a+b) <= (2*(a+z)-(a+b))*b,'majority bound');
      receipt.exactSamplingControls++;
    }
  }
}
receipt.twoCopyExamples=[];
receipt.threeLayoutPairTests=0;
receipt.q3SquareFreeInputs=0;
receipt.q3Translations=0;
function family(m) {
  const X=m/2,N=2**m, xmask=(1<<X)-1, ymask=N-1-xmask;
  const edges=Array.from({length:N},()=>new Uint8Array(m));
  for(let root=0;root<N;root++){
    let active=0,linear=0;
    for(let h=0;h<X/2;h++){active+=pop((root>>(2*h))&3)%2;linear+=(root>>(2*h+1))&1;}
    const q=(active*(active-1)/2+linear)%2;
    for(let i=0;i<X;i++)edges[root][i]=(active+pop((root>>(2*Math.floor(i/2)))&3)%2+(i&1))%2;
    for(let j=X;j<m;j++)edges[root][j]=(q+pop((root&ymask)&~(1<<j)))%2;
  }
  for(const shift of [ymask,3]) {
    const totals=[0,0,0,0], vacancies=[0,0,0,0];
    function value(parent,root,i) {
      if(parent<2) return edges[parent===0?root:root^shift][i];
      if(i<X) return edges[parent===2?root:root^shift][i];
      return (pop(root&~(1<<i))+(parent===3?1:0))%2;
    }
    for(let root=0;root<N;root++) {
      for(let i=0;i<m;i++) {
        if(root&(1<<i))continue;
        const bits=[0,1,2,3].map(parent=>value(parent,root,i));
        check(bits[0]+bits[1]===bits[2]+bits[3],'physical multiplicity');
        bits.forEach((v,parent)=>totals[parent]+=v);
        for(let j=0;j<i;j++) {
          if(root&(1<<j))continue;
          for(let parent=0;parent<4;parent++) {
            const occupied=bits[parent]+value(parent,root^(1<<j),i)+
              value(parent,root,j)+value(parent,root^(1<<i),j);
            check(occupied<4,'literal two-copy square');
            if(occupied===0) vacancies[parent]++;
          }
        }
      }
    }
    check(totals.every(x=>x===m*N/4),'each exchange keeps original size');
    check(vacancies[0]>0&&vacancies[0]===vacancies[1]&&
      vacancies[2]===0&&vacancies[3]===0,'covered complementary children');
    receipt.twoCopyExamples.push({dimension:m,shift,totals,vacancies});
  }
  function examine(mask,out) {
    const axes=Array.from({length:m},(_,i)=>i).filter(i=>mask&(1<<i)), k=axes.length;
    const x=pop(mask&xmask), y=k-x;
    let kept=0,empty=0;
    submasks(mask,s=>{
      const root=s|out;
      for(let u=0;u<k;u++){const i=axes[u];if(s&(1<<i))continue;
        kept+=edges[root][i];receipt.literalEdgeTests++;
        for(let v=0;v<u;v++){const j=axes[v];if(s&(1<<j))continue;
          const sides=edges[root][i]+edges[root^(1<<j)][i]+edges[root][j]+edges[root^(1<<i)][j];
          check(sides<4,'square-free on actual endpoints');
          if((i<X)===(j<X)){check(sides!==0,'no within-bank vacancy');receipt.zeroWithinSet++;}
          if(!sides)empty++;receipt.literalSquareTests++;
        }
      }
    });
    receipt.literalFaces++;
    if(x>=3&&y>=2) {
      check(2*kept===k*2**(k-1),'actual face balanced');
      check(4*empty===x*y*2**(k-2),'mixed vacancy');
      receipt.balancedMixedFaceChecks++;
    }
    if(k>m/2 && x>=3&&y>=2) {
      check(4*empty>=(m/2)*(k-m/2)*2**(k-2),'worst restriction');
      if(x===m/2&&out===0&&mask===((1<<k)-1))
        receipt.sharpness.push({n:m,dimension:k,retainedEdges:kept,emptySquares:empty});
    }
  }
  for(let mask=0;mask<N;mask++){
    const rest=(N-1)^mask, k=pop(mask);
    if(m===8)submasks(rest,out=>examine(mask,out));
    else if(mask===((1<<k)-1)||((mask*811)%191===0&&k>=5)){
      const proposed=[0,rest,rest&0x555,rest&0xaaa,rest&0x315];
      for(const out of new Set(proposed))examine(mask,out);
    }
  }
}

function threeLayouts() {
  for(let n=2;n<=100;n++) for(let b=0;2*b<=n;b++) {
    const words=[];
    for(const word of [4,2,1]) for(let t=0;t<Math.floor(b/2);t++) words.push(word);
    if(b%2) words.push(0);
    while(words.length<n) words.push(7);
    for(let k=0;k<3;k++)check(words.filter(w=>(w&(1<<k))===0).length===b,'bank size');
    for(let i=0;i<n;i++) for(let j=0;j<i;j++) {
      check((words[i]^words[j])!==7||!words[i]||!words[j],'directional cover');
      receipt.threeLayoutPairTests++;
    }
  }
}
function exhaustThree() {
  const n=3,N=8,den=24,pi=Array.from({length:N},(_,x)=>pop(x)%2);
  const roots=Array.from({length:N},(_,x)=>x);
  for(let g=0;g<4096;g++) {
    const f=Array.from({length:n},(_,i)=>roots.map(x=>{
      const b=x&((1<<i)-1),t=(x>>(i+1))<<i;
      return (g>>(4*i+b+t))&1;
    }));
    function vac(rows) {
      let total=0, pairs=[];
      for(let i=0;i<n;i++) for(let j=0;j<i;j++) {
        let empty=0;
        for(const x of roots) {
          const k=rows[i][x]+rows[i][x^(1<<j)]+rows[j][x]+rows[j][x^(1<<i)];
          if(k===4)return null;
          if(k===0)empty++;
        }
        total+=empty;pairs.push(empty);
      }
      return {total,pairs};
    }
    const old=vac(f); if(old===null)continue;
    const biases=f.map(row=>Math.abs(2*row.reduce((a,b)=>a+b,0)-N));
    const rad=f.map(row=>roots.filter(a=>roots.every(x=>
      (row[x]^row[x^a])===(row[0]^row[a]))));
    const anti=f.map((row,i)=>rad[i].filter(a=>row[a]!==row[0]));
    for(let i=0;i<n;i++) {
      check(biases[i]===0 ? 2*anti[i].length===rad[i].length :
        anti[i].length===0&&biases[i]**2===N*rad[i].length,'radical character');
    }
    let pair=0;
    for(let i=0;i<n;i++)for(let j=0;j<i;j++) {
      const deficit=Math.max(0,2*old.pairs[pair++]-biases[i]-biases[j]);
      check(2*N*Math.max(anti[i].length,anti[j].length)>=deficit**2,'pair anti bound');
    }
    let best=old.total;
    for(const a of roots) {
      const children=[0,1].map(c=>f.map((row,i)=>roots.map(x=>
        anti[i].includes(a)?(pi[x&~(1<<i)]^c):row[c===0?x:x^a])));
      for(let i=0;i<n;i++) {
        let count=f[i].reduce((s,b)=>s+b,0);
        for(const child of children)check(child[i].reduce((s,b)=>s+b,0)===count,'row counts');
        for(const x of roots)check(children[0][i][x]+children[1][i][x]===
          f[i][x]+f[i][x^a],'Q3 multiplicity');
      }
      const [left,right]=children.map(vac);
      check(left!==null&&right!==null&&left.total===right.total,'Q3 trade');
      check(left.pairs.every((v,k)=>v===right.pairs[k]),'same pair vacancies');
      best=Math.min(best,left.total);receipt.q3Translations++;
    }
    const deficit=Math.max(0,old.total-biases.reduce((s,b)=>s+b,0));
    check((old.total-best)*den**2>=2*deficit**3,'finite cubic descent');
    receipt.q3SquareFreeInputs++;
  }
}
threeLayouts();exhaustThree();

family(8);family(12);

function sliceBiasTest() {
  const list=[];
  for(let c=0;c<2048;c++) {
    let mask=0;
    for(let x=0;x<16;x++) {
      let y=c&1, pos=1;
      for(let i=0;i<4;i++,pos++)y^=((c>>pos)&(x>>i)&1);
      for(let i=0;i<4;i++)for(let j=0;j<i;j++,pos++)y^=((c>>pos)&(x>>i)&(x>>j)&1);
      mask|=y<<x;
    }
    list.push({mask,bias:16-2*pop(mask)});
  }
  let tested=0;
  for(const f of list)for(const g of list) {
    if((f.mask&g.mask)!==0||(f.mask|g.mask)===65535)continue;
    check(f.bias+g.bias===16+(16-2*pop(f.mask^g.mask)),'slice sign identity');
    check(Math.max(f.bias,g.bias)>=4,'slice quadratic rank witness');
    tested++;
  }
  return tested;
}
function sharpRankWitness(n) {
  const i=6,j=7,N=2**n;
  const bits=x=>Array.from({length:n},(_,k)=>(x>>k)&1);
  function row(x,k) {
    if(k!==i&&k!==j)return pop(x&~(1<<k))%2;
    const z=bits(x),F=(z[0]&z[2])^(z[1]&z[3]),G=F^(z[0]|z[1]);
    if(k===i)return F^(z[4]&z[j])^(n===8?z[5]:(z[5]&z[8]));
    return G^(z[5]&z[i])^(n===8?z[4]:(z[4]&z[9]));
  }
  const rows=Array.from({length:n},(_,k)=>Array.from({length:N},(_,x)=>row(x,k)));
  function rank(k) {
    let rad=0;
    for(let a=0;a<N;a++) {
      const d=rows[k][0]^rows[k][a];
      if(rows[k].every((v,x)=>(v^rows[k][x^a])===d))rad++;
    }
    return n-Math.log2(rad);
  }
  const ranks=[rank(i),rank(j)],counts=[0,0,0,0];
  check(ranks.every(r=>r===(n===8?6:8)),'sharp ranks');
  if(n===8)for(const k of [i,j])check(rows[k].reduce((s,b)=>s+b,0)===N/2,'balanced example');
  for(let x=0;x<N;x++)for(let a=0;a<n;a++) {
    check(rows[a][x]===rows[a][x^(1<<a)],'actual undirected edge');
    if(x&(1<<a))continue;
    for(let b=0;b<a;b++) {
      if(x&(1<<b))continue;
      const e=rows[a][x]+rows[a][x^(1<<b)]+rows[b][x]+rows[b][x^(1<<a)];
      check(e<4,'sharp witness square-free');counts[e]++;
      if(a===j&&b===i&&x===0)check(e===0,'actual sharp empty square');
    }
  }
  return {n,ranks,faceCounts:counts,markedRetained:
    [i,j].map(k=>rows[k].reduce((s,b)=>s+b,0)/2)};
}
receipt.sliceFunctionPairs=sliceBiasTest();
receipt.sharpRankWitnesses=[8,10].map(sharpRankWitness);

console.log(JSON.stringify(receipt,null,2));
